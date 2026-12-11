/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/ctreerestrict.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CTree
public import MathlibExt.Combinatorics.FourColor.GTree

/-!
# Restricting colour trees by chromogram trees

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`ctreerestrict.v`).

This is the second phase of a D-reducibility step: the match counts stored in a colour tree are
decreased by the matches of a set of chromograms that were just removed, and the colourings whose
counts fall to zero are removed. The result is a partition of the colour tree into the remaining
colourings and the removed ones.

## Main definitions

* `MetaMathlibExt.FourColor.CtreeRestriction`: a set of chromogram matches to remove, a list of
  pairs `(bs, gt)` of a bit stack and a chromogram tree.
* `MetaMathlibExt.FourColor.ctrSub r et`: the number of matches of `et` in `r`.
* `MetaMathlibExt.FourColor.ctrSplit`, `MetaMathlibExt.FourColor.ctrDecr`: continuation-passing
  splitting of a restriction along the first colour, and the leaf decrement loop.
* `MetaMathlibExt.FourColor.ctreeRestrict h ct r`: the partition of `ct` (of height `h + 1`) whose
  first component has the counts of `ct` minus those of `r`.
* `MetaMathlibExt.FourColor.sctreePartition`, `MetaMathlibExt.FourColor.ctreePartition`.

## Main statements

* `MetaMathlibExt.FourColor.ctree_restrict_correct`: `ctreeRestrict` returns a partition into
  proper trees whose first component has the decreased counts.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `ctree_restriction` (`CtrNil`, `CtrCons`) | `CtreeRestriction` (`nil`, `cons`) |
| `ctr_cons`, `ctr_sub`, `ctr_split` | `ctrCons`, `ctrSub`, `ctrSplit` |
| `csplit` (section-local) | `csplit` |
| `ctree_decr`, `ctr_decr`, `ctr_e_decr` | `ctreeDecr`, `ctrDecr`, `ctrEDecr` |
| `cdecr` (section-local) | `cdecr` |
| `ctree_cons_pairs`, `ctree_leaf_pair` | `ctreeConsPairs`, `ctreeLeafPair` |
| `sctree_partition`, `ctree_partition` | `sctreePartition`, `ctreePartition` |
| `ctree_restrict` | `ctreeRestrict` |
| each lemma `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm GramSymbol BitStack

/-- **Colour tree restrictions** (Gonthier's `ctree_restriction`): lists `(bs₁, gt₁), …` of bit
stacks and chromogram trees, each pair standing for the matches `(bs, et, w)` with
`matchpg bs et w` and `gtreeMem gt w`. -/
inductive CtreeRestriction where
  /-- The empty restriction. -/
  | nil
  /-- Add the matches of `(bs, t)`. -/
  | cons (bs : BitStack) (t : Gtree) (r : CtreeRestriction)
  deriving DecidableEq, Repr, Inhabited

/-- **Adding a pair** (Gonthier's `ctr_cons`): `ctrCons bs t r` is `r` if `t = empty`, and
`cons bs t r` otherwise. -/
def ctrCons (bs : BitStack) (t : Gtree) (r : CtreeRestriction) : CtreeRestriction :=
  if gtreeEmpty t then r else .cons bs t r

/-- **Restriction counts** (Gonthier's `ctr_sub`): `ctrSub r et = ∑ (bs, t) ∈ r, gtreeSub t bs et`,
the number of matches of the partial trace `et` in `r`. -/
def ctrSub : CtreeRestriction → Colseq → ℕ
  | .cons bs t r, et => gtreeSub t bs et + ctrSub r et
  | .nil, _ => 0

theorem ctr_sub_cons (bs : BitStack) (t : Gtree) (r : CtreeRestriction) (et : Colseq) :
    ctrSub (ctrCons bs t r) et = gtreeSub t bs et + ctrSub r et := by
  unfold ctrCons
  split
  · rename_i h; rw [gtree_emptyP.1 h, gtree_sub_empty, Nat.zero_add]
  · rfl

/-- **Splitting a restriction** (Gonthier's `ctr_split`): `ctrSplit k r₁ r₂ r₃ r` adds to each
`rᵢ` the pairs `(bs', t')` representing the matches `(bs', et, w)` that correspond one-to-one to
the matches `(bs, cᵢ :: et, s :: w)` of `r` (from the node entries of `r`; other entries match no
trace of length at least two), then calls `k` on the resulting triple. -/
def ctrSplit {A : Sort*} (k : CtreeRestriction → CtreeRestriction → CtreeRestriction → A) :
    CtreeRestriction → CtreeRestriction → CtreeRestriction → CtreeRestriction → A
  | r₁, r₂, r₃, .nil => k r₁ r₂ r₃
  | r₁, r₂, r₃, .cons bs (.node t₀ t₁ t₂ t₃) r' =>
    let dorec := fun r₂' r₃' =>
      match t₀ with
      | .empty => ctrSplit k (ctrCons bs t₁ r₁) r₂' r₃' r'
      | _ => ctrSplit k (ctrCons bs t₁ r₁) (.cons (bpush0 bs) t₀ r₂') (.cons (bpush1 bs) t₀ r₃') r'
    match bs with
    | bstack0 => dorec r₂ r₃
    | bpush0 bs' => dorec (ctrCons bs' t₂ r₂) (ctrCons bs' t₃ r₃)
    | bpush1 bs' => dorec (ctrCons bs' t₃ r₂) (ctrCons bs' t₂ r₃)
  | r₁, r₂, r₃, .cons _ _ r' => ctrSplit k r₁ r₂ r₃ r'

theorem ctr_split_some {A : Sort*} (k : CtreeRestriction → CtreeRestriction → CtreeRestriction → A)
    (bs : BitStack) (t₀ t₁ t₂ t₃ : Gtree) (r₁ r₂ r₃ r : CtreeRestriction) :
    ctrSplit k r₁ r₂ r₃ (.cons bs (.node t₀ t₁ t₂ t₃) r) =
      ctrSplit k (ctrCons bs t₁ r₁)
        (ctrCons (bpush0 bs) t₀ (match bs with
          | bstack0 => r₂ | bpush0 bs' => ctrCons bs' t₂ r₂ | bpush1 bs' => ctrCons bs' t₃ r₂))
        (ctrCons (bpush1 bs) t₀ (match bs with
          | bstack0 => r₃ | bpush0 bs' => ctrCons bs' t₃ r₃ | bpush1 bs' => ctrCons bs' t₂ r₃))
        r := by
  cases bs <;> cases t₀ <;> rfl

/-- The component selector `palette nil r₁ r₂ r₃ e` used with `ctrSplit`. -/
def ctrSel (e : Color) (r₁ r₂ r₃ : CtreeRestriction) : CtreeRestriction :=
  match e with
  | c0 => .nil
  | c1 => r₁
  | c2 => r₂
  | c3 => r₃

/-- **One component of a split** (Gonthier's section-local `csplit`):
`csplit r e = ctrSplit (ctrSel e) nil nil nil r`, the matches of `r` that start with colour `e`,
with that colour removed. -/
def csplit (r : CtreeRestriction) (e : Color) : CtreeRestriction :=
  ctrSplit (ctrSel e) .nil .nil .nil r

private theorem ctr_split_eq_aux {A : Sort*}
    (rk : CtreeRestriction → CtreeRestriction → CtreeRestriction → A) (r : CtreeRestriction) :
    ∀ r₁ r₂ r₃, ctrSplit rk r₁ r₂ r₃ r = rk (ctrSplit (ctrSel c1) r₁ r₂ r₃ r)
      (ctrSplit (ctrSel c2) r₁ r₂ r₃ r) (ctrSplit (ctrSel c3) r₁ r₂ r₃ r) := by
  induction r with
  | nil => intro r₁ r₂ r₃; rfl
  | cons bs t r ih =>
    intro r₁ r₂ r₃
    cases t with
    | node t₀ t₁ t₂ t₃ => simp only [ctr_split_some]; exact ih _ _ _
    | _ => exact ih r₁ r₂ r₃

theorem ctr_split_eq {A : Sort*} (rk : CtreeRestriction → CtreeRestriction → CtreeRestriction → A)
    (r : CtreeRestriction) :
    ctrSplit rk .nil .nil .nil r = rk (csplit r c1) (csplit r c2) (csplit r c3) :=
  ctr_split_eq_aux rk r _ _ _

@[simp] theorem ctrSub_nil_trace (r : CtreeRestriction) : ctrSub r [] = 0 := by
  induction r with
  | nil => rfl
  | cons bs t r ih => simp [ctrSub, ih, gtreeSub, matchCount]

private theorem match_count_0_len {st : SpecGtree} {et : Colseq}
    (hst : ∀ w, w.length = et.length → st w = false) (bs : BitStack) :
    matchCount st bs et = 0 := by
  induction et generalizing st bs with
  | nil => simp [matchCount, hst [] rfl]
  | cons e et ih =>
    have h' : ∀ s, ∀ w : Chromogram, w.length = et.length → st (s :: w) = false :=
      fun s w hw => hst (s :: w) (by simp [hw])
    cases e with
    | c0 => rfl
    | c1 => exact ih (h' _) bs
    | c2 => cases bs <;> simp [matchCount, ih (h' _)]
    | c3 => cases bs <;> simp [matchCount, ih (h' _)]

private theorem gtreeSub_nonnode {t : Gtree} (ht : ∀ t₀ t₁ t₂ t₃, t ≠ .node t₀ t₁ t₂ t₃)
    (bs : BitStack) (e e' : Color) (et : Colseq) : gtreeSub t bs (e :: e' :: et) = 0 := by
  apply match_count_0_len
  intro w hw
  rcases w with _ | ⟨s, _ | ⟨s', w⟩⟩
  · simp at hw
  · simp at hw
  · cases t with
    | node t₀ t₁ t₂ t₃ => exact absurd rfl (ht t₀ t₁ t₂ t₃)
    | _ => cases s <;> rfl

private theorem gtreeSub_node_cons (t₀ t₁ t₂ t₃ : Gtree) (bs : BitStack) (e : Color)
    (et : Colseq) :
    gtreeSub (.node t₀ t₁ t₂ t₃) bs (e :: et) =
      match e with
      | c0 => 0
      | c1 => gtreeSub t₁ bs et
      | c2 => gtreeSub t₀ (bpush0 bs) et +
          match bs with
          | bstack0 => 0
          | bpush0 bs' => gtreeSub t₂ bs' et
          | bpush1 bs' => gtreeSub t₃ bs' et
      | c3 => gtreeSub t₀ (bpush1 bs) et +
          match bs with
          | bstack0 => 0
          | bpush0 bs' => gtreeSub t₃ bs' et
          | bpush1 bs' => gtreeSub t₂ bs' et := by
  cases e <;> cases bs <;> rfl

private theorem ctr_sub_split_aux (e : Color) (et : Colseq) (het : et ≠ [])
    (r : CtreeRestriction) : ∀ r₁ r₂ r₃,
      ctrSub (ctrSplit (ctrSel e) r₁ r₂ r₃ r) et = ctrSub (ctrSel e r₁ r₂ r₃) et +
        ctrSub r (e :: et) := by
  induction r with
  | nil => intro r₁ r₂ r₃; simp [ctrSplit, ctrSub]
  | cons bs t r ih =>
    intro r₁ r₂ r₃
    cases t with
    | node t₀ t₁ t₂ t₃ =>
      rw [ctr_split_some, ih]
      simp only [ctrSub, gtreeSub_node_cons]
      cases e <;> cases bs <;> simp [ctrSel, ctr_sub_cons, ctrSub] <;> omega
    | _ =>
      rcases et with _ | ⟨e', et⟩
      · exact absurd rfl het
      · rw [show ctrSplit (ctrSel e) r₁ r₂ r₃ (.cons bs _ r) =
          ctrSplit (ctrSel e) r₁ r₂ r₃ r from rfl, ih]
        simp only [ctrSub]
        rw [gtreeSub_nonnode (by simp) bs e e' et]
        omega

theorem ctr_sub_csplit (r : CtreeRestriction) (e : Color) (et : Colseq) :
    ctrSub (csplit r e) et = if et = [] then 0 else ctrSub r (e :: et) := by
  split
  · rename_i h; subst h; simp
  · rename_i h
    rw [csplit, ctr_sub_split_aux e et h r]
    cases e <;> simp [ctrSel, ctrSub]

/-! ### Decrementing leaves -/

/-- **Leaf decrement** (Gonthier's `ctree_decr`): `ctreeDecr lf n` pops `n` leaves from `lf` (or
as many as there are). -/
def ctreeDecr : Ctree → ℕ → Ctree
  | .leaf lf', n + 1 => ctreeDecr lf' n
  | lf, _ => lf

theorem ctree_val_decr (m n : ℕ) : ctreeDecr (ctreeLeafOf m) n = ctreeLeafOf (m - n) := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => simp [ctreeLeafOf, ctreeDecr]
    | succ m => exact (ih m).trans (by rw [Nat.add_sub_add_right])

theorem ctree_no_decr {t : Ctree} (ht : ctreeLeaf t = false) (n : ℕ) : ctreeDecr t n = t := by
  cases t <;> cases n <;> simp_all [ctreeLeaf, ctreeDecr]

/-- The one-leaf decrement step of `ctrDecr` (Gonthier's local `dlf`): `ctreeDlf lf k` calls `k`
on `lf'` if `lf = leaf lf'`, and on `lf` otherwise. -/
def ctreeDlf {A : Sort*} (lf : Ctree) (k : Ctree → A) : A :=
  match lf with
  | .leaf lf' => k lf'
  | _ => k lf

/-- Gonthier's local `dlf1`: decrement the first of three leaves, then continue with `k`. -/
def ctreeDlf1 {A : Sort*} (k : Ctree → Ctree → Ctree → A) (lf₁ lf₂ lf₃ : Ctree) : A :=
  ctreeDlf lf₁ (fun lf₁' => k lf₁' lf₂ lf₃)

/-- Gonthier's local `dlf2`: decrement the second of three leaves, then continue with `k`. -/
def ctreeDlf2 {A : Sort*} (k : Ctree → Ctree → Ctree → A) (lf₁ lf₂ lf₃ : Ctree) : A :=
  ctreeDlf lf₂ (fun lf₂' => k lf₁ lf₂' lf₃)

/-- Gonthier's local `dlf3`: decrement the third of three leaves, then continue with `k`. -/
def ctreeDlf3 {A : Sort*} (k : Ctree → Ctree → Ctree → A) (lf₁ lf₂ lf₃ : Ctree) : A :=
  ctreeDlf lf₃ (fun lf₃' => k lf₁ lf₂ lf₃')

/-- **Decrementing three leaves** (Gonthier's `ctr_decr`): `ctrDecr k lf₁ lf₂ lf₃ r` decrements
each leaf `lfᵢ` by the number of matches of the one-colour trace `[cᵢ]` in `r` (each pair of `r`
with a leaf chromogram tree removes at most one leaf from each `lfᵢ`), then calls `k` on the
results. -/
def ctrDecr {A : Sort*} (k : Ctree → Ctree → Ctree → A) :
    Ctree → Ctree → Ctree → CtreeRestriction → A
  | lf₁, lf₂, lf₃, .nil => k lf₁ lf₂ lf₃
  | lf₁, lf₂, lf₃, .cons bs t r' =>
    let lfk := fun lf₁' lf₂' lf₃' => ctrDecr k lf₁' lf₂' lf₃' r'
    match t, bs with
    | .leaf0, _ => ctreeDlf2 (ctreeDlf3 lfk) lf₁ lf₂ lf₃
    | .leaf1, _ => ctreeDlf1 lfk lf₁ lf₂ lf₃
    | .leaf2, bpush0 _ => ctreeDlf2 lfk lf₁ lf₂ lf₃
    | .leaf2, bpush1 _ => ctreeDlf3 lfk lf₁ lf₂ lf₃
    | .leaf3, bpush0 _ => ctreeDlf3 lfk lf₁ lf₂ lf₃
    | .leaf3, bpush1 _ => ctreeDlf2 lfk lf₁ lf₂ lf₃
    | .leaf01, _ => ctreeDlf1 (ctreeDlf2 (ctreeDlf3 lfk)) lf₁ lf₂ lf₃
    | .leaf12, bstack0 => ctreeDlf1 lfk lf₁ lf₂ lf₃
    | .leaf12, bpush0 _ => ctreeDlf1 (ctreeDlf2 lfk) lf₁ lf₂ lf₃
    | .leaf12, bpush1 _ => ctreeDlf1 (ctreeDlf3 lfk) lf₁ lf₂ lf₃
    | .leaf13, bstack0 => ctreeDlf1 lfk lf₁ lf₂ lf₃
    | .leaf13, bpush0 _ => ctreeDlf1 (ctreeDlf3 lfk) lf₁ lf₂ lf₃
    | .leaf13, bpush1 _ => ctreeDlf1 (ctreeDlf2 lfk) lf₁ lf₂ lf₃
    | .leaf23, bpush0 _ => ctreeDlf2 (ctreeDlf3 lfk) lf₁ lf₂ lf₃
    | .leaf23, bpush1 _ => ctreeDlf2 (ctreeDlf3 lfk) lf₁ lf₂ lf₃
    | _, _ => lfk lf₁ lf₂ lf₃

/-- **One-colour decrement** (Gonthier's `ctr_e_decr`):
`ctrEDecr bs t e lf = ctreeDecr lf (gtreeSub t bs [e])`. -/
def ctrEDecr (bs : BitStack) (t : Gtree) (e : Color) (lf : Ctree) : Ctree :=
  ctreeDecr lf (gtreeSub t bs [e])

private theorem ctreeDlf_eq {A : Sort*} (lf : Ctree) (k : Ctree → A) :
    ctreeDlf lf k = k (ctreeDecr lf 1) := by
  cases lf with
  | leaf t => cases t <;> rfl
  | _ => rfl

theorem ctr_decr_some {A : Sort*} (k : Ctree → Ctree → Ctree → A) (lf₁ lf₂ lf₃ : Ctree)
    (bs : BitStack) (t : Gtree) (r : CtreeRestriction) :
    ctrDecr k lf₁ lf₂ lf₃ (.cons bs t r) =
      ctrDecr k (ctrEDecr bs t c1 lf₁) (ctrEDecr bs t c2 lf₂) (ctrEDecr bs t c3 lf₃) r := by
  have h0 : ∀ lf, ctreeDecr lf 0 = lf := fun lf => by cases lf <;> rfl
  cases t with
  | node t₀ t₁ t₂ t₃ =>
    simp only [ctrEDecr, gtree_sub_node_0 bs t₀ t₁ t₂ t₃ (show [c1].length - 1 = 0 from rfl),
      gtree_sub_node_0 bs t₀ t₁ t₂ t₃ (show [c2].length - 1 = 0 from rfl),
      gtree_sub_node_0 bs t₀ t₁ t₂ t₃ (show [c3].length - 1 = 0 from rfl), h0]
    cases bs <;> rfl
  | empty => simp only [ctrEDecr, gtree_sub_empty, h0]; cases bs <;> rfl
  | _ =>
    cases bs <;>
      simp only [ctrDecr, ctreeDlf1, ctreeDlf2, ctreeDlf3, ctreeDlf_eq, ctrEDecr] <;>
      simp [gtreeSub, matchCount, gtreeMem, h0]

/-- **One component of a decrement** (Gonthier's section-local `cdecr`):
`cdecr e = ctrDecr (fun ct₁ ct₂ ct₃ => palette empty ct₁ ct₂ ct₃ e)`. -/
def cdecr (e : Color) : Ctree → Ctree → Ctree → CtreeRestriction → Ctree :=
  ctrDecr (fun ct₁ ct₂ ct₃ => match e with | c0 => .empty | c1 => ct₁ | c2 => ct₂ | c3 => ct₃)

theorem ctr_decr_eq {A : Sort*} (lfk : Ctree → Ctree → Ctree → A) (lf₁ lf₂ lf₃ : Ctree)
    (r : CtreeRestriction) :
    ctrDecr lfk lf₁ lf₂ lf₃ r =
      lfk (cdecr c1 lf₁ lf₂ lf₃ r) (cdecr c2 lf₁ lf₂ lf₃ r) (cdecr c3 lf₁ lf₂ lf₃ r) := by
  induction r generalizing lf₁ lf₂ lf₃ with
  | nil => rfl
  | cons bs t r ih => simp only [cdecr, ctr_decr_some] at ih ⊢; exact ih _ _ _

theorem ctree_proper_leaf_of_val {lf : Ctree} (h : ctreeProper 0 lf) :
    lf = ctreeLeafOf (ctreeSub lf []) := by
  induction lf with
  | node => simp [ctreeProper] at h
  | leaf lf ih => simp only [ctreeSub_leaf_nil, ctreeLeafOf]; exact congrArg _ (ih h)
  | empty => rfl

private theorem cdecr_leaf_aux (e : Color) (r : CtreeRestriction) :
    ∀ lf₁ lf₂ lf₃, ctreeProper 0 lf₁ → ctreeProper 0 lf₂ → ctreeProper 0 lf₃ →
      cdecr e lf₁ lf₂ lf₃ r = ctreeLeafOf (ctreeSub (.node lf₁ lf₂ lf₃) [e] - ctrSub r [e]) := by
  have hp : ∀ lf, ctreeProper 0 lf → ∀ n, ctreeProper 0 (ctreeDecr lf n) := by
    intro lf hlf n
    rw [ctree_proper_leaf_of_val hlf, ctree_val_decr]
    exact ctree_leaf_of_proper _
  have hv : ∀ lf, ctreeProper 0 lf → ∀ n,
      ctreeSub (ctreeDecr lf n) [] = ctreeSub lf [] - n := by
    intro lf hlf n
    rw [ctree_proper_leaf_of_val hlf, ctree_val_decr, ctree_sub_leaf_of, ctree_sub_leaf_of]
    simp
  induction r with
  | nil =>
    intro lf₁ lf₂ lf₃ h₁ h₂ h₃
    cases e
    · rfl
    · change lf₁ = ctreeLeafOf (ctreeSub lf₁ [] - 0)
      simpa using ctree_proper_leaf_of_val h₁
    · change lf₂ = ctreeLeafOf (ctreeSub lf₂ [] - 0)
      simpa using ctree_proper_leaf_of_val h₂
    · change lf₃ = ctreeLeafOf (ctreeSub lf₃ [] - 0)
      simpa using ctree_proper_leaf_of_val h₃
  | cons bs t r ih =>
    intro lf₁ lf₂ lf₃ h₁ h₂ h₃
    simp only [cdecr] at ih ⊢
    rw [ctr_decr_some]
    simp only [ctrEDecr]
    rw [ih _ _ _ (hp _ h₁ _) (hp _ h₂ _) (hp _ h₃ _)]
    cases e
    · simp only [ctreeSub_node_c0', Nat.zero_sub]
    · simp only [ctreeSub_node_c1, hv _ h₁, ctrSub, Nat.sub_sub]
    · simp only [ctreeSub_node_c2, hv _ h₂, ctrSub, Nat.sub_sub]
    · simp only [ctreeSub_node_c3, hv _ h₃, ctrSub, Nat.sub_sub]

theorem cdecr_leaf (e : Color) (lf₁ lf₂ lf₃ : Ctree) (r : CtreeRestriction)
    (h : ctreeProper 1 (ctreeCons lf₁ lf₂ lf₃)) :
    cdecr e lf₁ lf₂ lf₃ r =
      ctreeLeafOf (ctreeSub (ctreeCons lf₁ lf₂ lf₃) [e] - ctrSub r [e]) := by
  have hs := fun c => ctree_proper_sel c h
  simp only [ctree_sel_cons] at hs
  rw [ctree_sub_cons]
  exact cdecr_leaf_aux e r lf₁ lf₂ lf₃ (hs c1) (hs c2) (hs c3)

/-! ### Pairs and partitions -/

/-- **Pairs of nodes** (Gonthier's `ctree_cons_pairs`): from pairs `⟨tᵢ, tᵢ'⟩`, the pair
`⟨ctreeCons t₁ t₂ t₃, ctreeCons t₁' t₂' t₃'⟩`, computed strictly in all six subtrees. -/
def ctreeConsPairs (pt₁ pt₂ pt₃ : CtreePair) : CtreePair :=
  match pt₁, pt₂, pt₃ with
  | ⟨t₁, t₁'⟩, ⟨t₂, t₂'⟩, ⟨t₃, t₃'⟩ =>
    let t := Ctree.node t₁ t₂ t₃
    let t' := Ctree.node t₁' t₂' t₃'
    match ctreeEmptyNode t, ctreeEmptyNode t' with
    | true, true => ⟨.empty, .empty⟩
    | true, false => ⟨.empty, t'⟩
    | false, true => ⟨t, .empty⟩
    | false, false => ⟨t, t'⟩

theorem ctree_cons_pairs_spec (t₁ t₁' t₂ t₂' t₃ t₃' : Ctree) :
    ctreeConsPairs ⟨t₁, t₁'⟩ ⟨t₂, t₂'⟩ ⟨t₃, t₃'⟩ =
      ⟨ctreeCons t₁ t₂ t₃, ctreeCons t₁' t₂' t₃'⟩ := by
  rw [ctree_cons_spec, ctree_cons_spec]
  simp only [ctreeConsPairs]
  cases ctreeEmptyNode (.node t₁ t₂ t₃) <;> cases ctreeEmptyNode (.node t₁' t₂' t₃') <;> rfl

/-- **Partitions of specifications** (Gonthier's `sctree_partition`): `st'` and `st''` partition
`st`, that is for every `et`, `(if st et then st' et == st'' et else st' et || st'' et) = false`:
exactly one of `st' et`, `st'' et` holds when `st et` does, and neither otherwise. -/
def sctreePartition (st st' st'' : Colseq → Bool) : Prop :=
  ∀ et, (if st et then st' et == st'' et else st' et || st'' et) = false

/-- **Partition pairs** (Gonthier's `ctree_partition`): the components of `⟨t', t''⟩` partition
`t`, that is `sctreePartition (ctreeMem t) (ctreeMem t') (ctreeMem t'')`; match counts need not add
up. -/
def ctreePartition (t : Ctree) : CtreePair → Prop
  | ⟨t', t''⟩ => sctreePartition (ctreeMem t) (ctreeMem t') (ctreeMem t'')

theorem ctree_cons_pairs_partition {t₁ t₂ t₃ : Ctree} {pt₁ pt₂ pt₃ : CtreePair}
    (h₁ : ctreePartition t₁ pt₁) (h₂ : ctreePartition t₂ pt₂) (h₃ : ctreePartition t₃ pt₃) :
    ctreePartition (.node t₁ t₂ t₃) (ctreeConsPairs pt₁ pt₂ pt₃) := by
  obtain ⟨t₁', t₁''⟩ := pt₁
  obtain ⟨t₂', t₂''⟩ := pt₂
  obtain ⟨t₃', t₃''⟩ := pt₃
  rw [ctree_cons_pairs_spec]
  intro et
  simp only [ctree_mem_cons]
  rcases et with _ | ⟨e, et⟩
  · simp [ctreeMem]
  · simp only [ctree_mem_sel]
    cases e
    · simp [ctreeSel]
    · exact h₁ et
    · exact h₂ et
    · exact h₃ et

theorem ctree_sub0_cons_pairs (pt₁ pt₂ pt₃ : CtreePair) (et : Colseq) :
    ctreeSub (ctreePairSub (ctreeConsPairs pt₁ pt₂ pt₃) false) et =
      ctreeSub (.node (ctreePairSub pt₁ false) (ctreePairSub pt₂ false)
        (ctreePairSub pt₃ false)) et := by
  obtain ⟨_, _⟩ := pt₁; obtain ⟨_, _⟩ := pt₂; obtain ⟨_, _⟩ := pt₃
  rw [ctree_cons_pairs_spec]
  exact ctree_sub_cons _ _ _ et

/-- **Partitions of height-one trees** (Gonthier's `ctree_leaf_pair`): the pair
`⟨ctreeCons lf₁' lf₂' lf₃', ctreeCons l₁ l₂ l₃⟩` with `lᵢ = lfᵢ` if `lfᵢ' = empty` and
`lᵢ = empty` otherwise (the removed leaves); the case analysis is strict and reuses the empty
subtrees. -/
def ctreeLeafPair (lf₁ lf₂ lf₃ lf₁' lf₂' lf₃' : Ctree) : CtreePair :=
  let lf' := Ctree.node lf₁' lf₂' lf₃'
  match lf₁', lf₂', lf₃' with
  | .empty, .empty, .empty => ⟨lf₁', ctreeCons lf₁ lf₂ lf₃⟩
  | .empty, .empty, _ => ⟨lf', ctreeCons lf₁ lf₂ lf₁'⟩
  | .empty, _, .empty => ⟨lf', ctreeCons lf₁ lf₁' lf₃⟩
  | .empty, _, _ => ⟨lf', ctreeCons lf₁ lf₁' lf₁'⟩
  | _, .empty, .empty => ⟨lf', ctreeCons lf₂' lf₂ lf₃⟩
  | _, .empty, _ => ⟨lf', ctreeCons lf₂' lf₂ lf₂'⟩
  | _, _, .empty => ⟨lf', ctreeCons lf₃' lf₃' lf₃⟩
  | _, _, _ => ⟨lf', .empty⟩

theorem ctree_leaf_pair_spec (lf₁ lf₂ lf₃ lf₁' lf₂' lf₃' : Ctree) :
    ctreeLeafPair lf₁ lf₂ lf₃ lf₁' lf₂' lf₃' =
      ⟨ctreeCons lf₁' lf₂' lf₃',
        ctreeCons (if ctreeEmpty lf₁' then lf₁ else .empty)
          (if ctreeEmpty lf₂' then lf₂ else .empty) (if ctreeEmpty lf₃' then lf₃ else .empty)⟩ := by
  cases lf₁' <;> cases lf₂' <;> cases lf₃' <;> rfl

/-! ### Restriction -/

/-- **Restriction** (Gonthier's `ctree_restrict`): `ctreeRestrict h t r` is the partition of `t`
(of height `h + 1`) whose first component holds the counts of `t` minus those of `r`, the second
component holding the traces whose count dropped to zero: `⟨t, empty⟩` if `r = nil`; on a node of
height `h + 2`, the pairs of the three subtrees restricted by `csplit r cᵢ`, recombined by
`ctreeConsPairs`; on a node of height `1`, the leaf decrement `ctrDecr` followed by
`ctreeLeafPair`; and `ctreeEmptyPair` otherwise. -/
def ctreeRestrict : ℕ → Ctree → CtreeRestriction → CtreePair
  | _, t, .nil => ⟨t, .empty⟩
  | h + 1, .node t₁ t₂ t₃, r =>
    ctrSplit (fun r₁ r₂ r₃ => ctreeConsPairs (ctreeRestrict h t₁ r₁) (ctreeRestrict h t₂ r₂)
      (ctreeRestrict h t₃ r₃)) .nil .nil .nil r
  | 0, .node lf₁ lf₂ lf₃, r => ctrDecr (ctreeLeafPair lf₁ lf₂ lf₃) lf₁ lf₂ lf₃ r
  | _, _, _ => ctreeEmptyPair
termination_by structural h => h

private theorem ctreeRestrict_nil (h : ℕ) (t : Ctree) : ctreeRestrict h t .nil = ⟨t, .empty⟩ := by
  cases h <;> cases t <;> rfl

private theorem ctreePartition_left (t : Ctree) : ctreePartition t ⟨t, .empty⟩ := by
  intro et; cases ctreeMem t et <;> simp

private theorem ctreePartition_empty : ctreePartition .empty ctreeEmptyPair := by
  intro et; simp

private theorem ctreeEmpty_leafOf (m : ℕ) : ctreeEmpty (ctreeLeafOf m) = (m == 0) := by
  cases m <;> rfl

private theorem ctreeSub_nil_of_proper {h : ℕ} {t : Ctree} (ht : ctreeProper (h + 1) t) :
    ctreeSub t [] = 0 := by
  cases t with
  | node => rfl
  | leaf => simp [ctreeProper] at ht
  | empty => rfl

/-- The partition property of one coordinate of a height-one restriction. -/
private theorem leaf_partition (n x : ℕ) (et : Colseq) :
    (if ctreeMem (ctreeLeafOf n) et then
        ctreeMem (ctreeLeafOf (n - x)) et ==
          ctreeMem (if ctreeEmpty (ctreeLeafOf (n - x)) then ctreeLeafOf n else .empty) et
      else ctreeMem (ctreeLeafOf (n - x)) et ||
          ctreeMem (if ctreeEmpty (ctreeLeafOf (n - x)) then ctreeLeafOf n else .empty) et) =
      false := by
  rw [ctreeEmpty_leafOf]
  rcases et with _ | ⟨e, et⟩
  · by_cases h : n - x = 0 <;> by_cases hn : n = 0 <;>
      simp [ctreeMem, ctree_sub_leaf_of, h, hn]
  · by_cases h : n - x = 0 <;> simp [ctreeMem, ctree_sub_leaf_of, h]

theorem ctree_restrict_correct (h : ℕ) (t : Ctree) (r : CtreeRestriction)
    (ht : ctreeProper (h + 1) t) :
    (∀ b, ctreeProper (h + 1) (ctreePairSub (ctreeRestrict h t r) b)) ∧
      ctreePartition t (ctreeRestrict h t r) ∧
      ∀ et, ctreeSub (ctreePairSub (ctreeRestrict h t r) false) et =
        ctreeSub t et - ctrSub r et := by
  rcases r with _ | ⟨bs, g, r'⟩
  · rw [ctreeRestrict_nil]
    exact ⟨fun b => by cases b; exacts [ht, trivial], ctreePartition_left t,
      fun et => by simp [ctreePairSub, ctrSub]⟩
  induction h generalizing t bs g r' with
  | zero =>
    cases t with
    | leaf => simp [ctreeProper] at ht
    | empty =>
      refine ⟨fun b => by cases b <;> trivial, ctreePartition_empty, fun et => ?_⟩
      simp [ctreeRestrict, ctreePairSub, ctreeEmptyPair]
    | node lf₁ lf₂ lf₃ =>
      obtain ⟨hne, h₁, h₂, h₃⟩ := ht
      have hc : ctreeCons lf₁ lf₂ lf₃ = .node lf₁ lf₂ lf₃ := by
        rw [ctree_cons_spec]; simp [hne]
      have hp1 : ctreeProper 1 (ctreeCons lf₁ lf₂ lf₃) := by rw [hc]; exact ⟨hne, h₁, h₂, h₃⟩
      change (∀ b, ctreeProper 1 (ctreePairSub (ctrDecr (ctreeLeafPair lf₁ lf₂ lf₃) lf₁ lf₂ lf₃
          (.cons bs g r')) b)) ∧ ctreePartition (.node lf₁ lf₂ lf₃)
          (ctrDecr (ctreeLeafPair lf₁ lf₂ lf₃) lf₁ lf₂ lf₃ (.cons bs g r')) ∧
        ∀ et, ctreeSub (ctreePairSub (ctrDecr (ctreeLeafPair lf₁ lf₂ lf₃) lf₁ lf₂ lf₃
          (.cons bs g r')) false) et = ctreeSub (.node lf₁ lf₂ lf₃) et - ctrSub (.cons bs g r') et
      rw [ctr_decr_eq, ctree_leaf_pair_spec, cdecr_leaf _ _ _ _ _ hp1, cdecr_leaf _ _ _ _ _ hp1,
        cdecr_leaf _ _ _ _ _ hp1, hc]
      obtain ⟨n₁, rfl⟩ : ∃ n, lf₁ = ctreeLeafOf n := ⟨_, ctree_proper_leaf_of_val h₁⟩
      obtain ⟨n₂, rfl⟩ : ∃ n, lf₂ = ctreeLeafOf n := ⟨_, ctree_proper_leaf_of_val h₂⟩
      obtain ⟨n₃, rfl⟩ : ∃ n, lf₃ = ctreeLeafOf n := ⟨_, ctree_proper_leaf_of_val h₃⟩
      simp only [ctreeSub_node_c1, ctreeSub_node_c2, ctreeSub_node_c3, ctree_sub_leaf_of,
        ite_true]
      generalize ctrSub (.cons bs g r') = x
      refine ⟨fun b => ?_, fun et => ?_, fun et => ?_⟩
      · cases b
        · exact ctree_cons_proper (ctree_leaf_of_proper _) (ctree_leaf_of_proper _)
            (ctree_leaf_of_proper _)
        · apply ctree_cons_proper <;> split <;> first | exact ctree_leaf_of_proper _ | trivial
      · simp only [ctree_mem_cons]
        rcases et with _ | ⟨e, et⟩
        · simp [ctreeMem]
        · simp only [ctree_mem_sel]
          cases e
          · simp [ctreeSel]
          · exact leaf_partition _ _ et
          · exact leaf_partition _ _ et
          · exact leaf_partition _ _ et
      · simp only [ctreePairSub, ctree_sub_cons]
        rcases et with _ | ⟨e, et⟩
        · simp
        · rcases et with _ | ⟨e', et⟩
          · cases e <;> simp [ctree_sub_leaf_of]
          · cases e <;> simp [ctree_sub_leaf_of]
  | succ h ih =>
    cases t with
    | leaf => simp [ctreeProper] at ht
    | empty =>
      refine ⟨fun b => by cases b <;> trivial, ctreePartition_empty, fun et => ?_⟩
      simp [ctreeRestrict, ctreePairSub, ctreeEmptyPair]
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      have key : ∀ (u : Ctree) (hu : ctreeProper (h + 1) u) (e : Color),
          (∀ b, ctreeProper (h + 1) (ctreePairSub (ctreeRestrict h u (csplit (.cons bs g r') e)) b))
            ∧ ctreePartition u (ctreeRestrict h u (csplit (.cons bs g r') e)) ∧
            ∀ et, ctreeSub (ctreePairSub (ctreeRestrict h u (csplit (.cons bs g r') e)) false) et =
              ctreeSub u et - ctrSub (csplit (.cons bs g r') e) et := by
        intro u hu e
        rcases hcs : csplit (.cons bs g r') e with _ | ⟨bs', g', r''⟩
        · rw [ctreeRestrict_nil]
          exact ⟨fun b => by cases b; exacts [hu, trivial], ctreePartition_left u,
            fun et => by simp [ctreePairSub, ctrSub]⟩
        · exact ih u hu bs' g' r''
      have hR : ctreeRestrict (h + 1) (.node t₁ t₂ t₃) (.cons bs g r') =
          ctreeConsPairs (ctreeRestrict h t₁ (csplit (.cons bs g r') c1))
            (ctreeRestrict h t₂ (csplit (.cons bs g r') c2))
            (ctreeRestrict h t₃ (csplit (.cons bs g r') c3)) :=
        ctr_split_eq _ _
      rw [hR]
      obtain ⟨p₁, q₁, s₁⟩ := key t₁ h₁ c1
      obtain ⟨p₂, q₂, s₂⟩ := key t₂ h₂ c2
      obtain ⟨p₃, q₃, s₃⟩ := key t₃ h₃ c3
      refine ⟨fun b => ?_, ctree_cons_pairs_partition q₁ q₂ q₃, fun et => ?_⟩
      · revert p₁ p₂ p₃
        generalize ctreeRestrict h t₁ (csplit (.cons bs g r') c1) = pt₁
        generalize ctreeRestrict h t₂ (csplit (.cons bs g r') c2) = pt₂
        generalize ctreeRestrict h t₃ (csplit (.cons bs g r') c3) = pt₃
        intro p₁ p₂ p₃
        obtain ⟨_, _⟩ := pt₁; obtain ⟨_, _⟩ := pt₂; obtain ⟨_, _⟩ := pt₃
        rw [ctree_cons_pairs_spec]
        cases b
        · exact ctree_cons_proper (p₁ false) (p₂ false) (p₃ false)
        · exact ctree_cons_proper (p₁ true) (p₂ true) (p₃ true)
      · rw [ctree_sub0_cons_pairs]
        rcases et with _ | ⟨e, et⟩
        · simp
        · cases e
          · simp only [ctreeSub_node_c0', Nat.zero_sub]
          · rw [ctreeSub_node_c1, ctreeSub_node_c1, s₁, ctr_sub_csplit]
            split
            · rename_i he; subst he; simp [ctreeSub_nil_of_proper h₁]
            · rfl
          · rw [ctreeSub_node_c2, ctreeSub_node_c2, s₂, ctr_sub_csplit]
            split
            · rename_i he; subst he; simp [ctreeSub_nil_of_proper h₂]
            · rfl
          · rw [ctreeSub_node_c3, ctreeSub_node_c3, s₃, ctr_sub_csplit]
            split
            · rename_i he; subst he; simp [ctreeSub_nil_of_proper h₃]
            · rfl

end MetaMathlibExt.FourColor
