/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/kempetree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier

`theories/proof/birkhoff.v` (math-comp/fourcolor), for `ctree_pick_rev`:
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.InitCTree
public import MathlibExt.Combinatorics.FourColor.InitGTree
public import MathlibExt.Combinatorics.FourColor.CTreeRestrict
public import MathlibExt.Combinatorics.FourColor.GTreeRestrict
public import MathlibExt.Combinatorics.FourColor.CfColor

/-!
# The Kempe closure tree

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`kempetree.v`; `ctree_pick_rev` comes from `birkhoff.v`).

The reducibility steps are put together to compute the Kempe closure tree of a set of ring
colourings, which tests D-reducibility directly. Starting from the full colour and chromogram
trees, colourings and chromograms are alternately removed: chromograms matching a removed
colouring, then colourings left with no matching chromogram, until a fixpoint is reached.

## Main definitions

* `MetaMathlibExt.FourColor.ctreeSize t`: the number of different traces stored in `t`.
* `MetaMathlibExt.FourColor.kempeTreeClosure h d ctu ctr gtu`: the closure computation for trees
  of height `h + 1`, with `3 ^ d` restriction cycles at most.
* `MetaMathlibExt.FourColor.KempeValid h P ctu ctr gtr gtu`: a valid intermediate state.
* `MetaMathlibExt.FourColor.KempeComplete P sz ctu ctr gtr gtu`: a complete state, up to size
  `sz`.
* `MetaMathlibExt.FourColor.ctreePickRev t' t`: a complete trace whose even partial trace is in
  `t'` and whose reversal is in `t`.
* `MetaMathlibExt.FourColor.kempeTree cp`: the Kempe closure tree of the ring colourings of the
  configuration map of `cp`.

## Main statements

* `MetaMathlibExt.FourColor.kempeTreeClosure_correct`: the closure preserves validity and reaches
  completeness.
* `MetaMathlibExt.FourColor.kempe_validP`, `MetaMathlibExt.FourColor.kempe_completeP`: the traces
  missing from a valid (and complete) closure tree are (exactly) those in the Kempe co-closure.
* `MetaMathlibExt.FourColor.kempe_valid_init`, `MetaMathlibExt.FourColor.kempe_valid_restrict`,
  `MetaMathlibExt.FourColor.kempe_complete_init`: the initial states.
* `MetaMathlibExt.FourColor.kempe_treeP`: the traces missing from `kempeTree cp` are exactly those
  in the Kempe co-closure of the ring traces of `cpmap cp`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `ctree_size` | `ctreeSize` |
| `ktc_step`, `ktc_step2c`, `ktc_dostep2c` | `ktcStep`, `ktcStep2c`, `ktcDostep2c` |
| `Kempe_tree_closure` | `kempeTreeClosure` |
| `Kempe_valid`, `Kempe_complete` | `KempeValid`, `KempeComplete` |
| `Kempe_tree_closure_correct` | `kempeTreeClosure_correct` |
| `Kempe_validP`, `Kempe_completeP` | `kempe_validP`, `kempe_completeP` |
| `Kempe_valid_restrict`, `Kempe_valid_init` | `kempe_valid_restrict`, `kempe_valid_init` |
| `Kempe_complete_init` | `kempe_complete_init` |
| `ctree_pick_rev_rec`, `ctree_pick_rev` | `ctreePickRevRec`, `ctreePickRev` |
| `Kempe_tree`, `Kempe_treeP` | `kempeTree`, `kempe_treeP` |
| other lemmas `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm GramSymbol BitStack

/-! ### Tree sizes -/

/-- **Tree size** (Gonthier's `ctree_size`): the number of different traces stored in a colour
tree, `size (node t₁ t₂ t₃) = size t₁ + (size t₂ + size t₃)`, `size (leaf _) = 1`,
`size empty = 0`. -/
def ctreeSize : Ctree → ℕ
  | .node t₁ t₂ t₃ => ctreeSize t₁ + (ctreeSize t₂ + ctreeSize t₃)
  | .leaf _ => 1
  | .empty => 0

private theorem ctreeSize_eq_zero {t : Ctree} (h : ∀ et, ctreeMem t et = false) :
    ctreeSize t = 0 := by
  induction t with
  | node t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    simp only [ctreeSize, ih₁ fun et => h (c1 :: et), ih₂ fun et => h (c2 :: et),
      ih₃ fun et => h (c3 :: et)]
  | leaf => simpa [ctreeMem] using h []
  | empty => rfl

private theorem ctreeSize_sel {t : Ctree} (h : ctreeMem t [] = false) :
    ctreeSize t = ctreeSize (ctreeSel t c1) + (ctreeSize (ctreeSel t c2) +
      ctreeSize (ctreeSel t c3)) := by
  cases t with
  | node => rfl
  | leaf => simp [ctreeMem] at h
  | empty => rfl

theorem ctree_size_partition {t t' t'' : Ctree} (h : ctreePartition t ⟨t', t''⟩) :
    ctreeSize t = ctreeSize t' + ctreeSize t'' := by
  induction t generalizing t' t'' with
  | node t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    have h0 := h []
    have hn : ctreeMem (.node t₁ t₂ t₃) [] = false := by simp [ctreeMem]
    rw [hn] at h0
    simp only [ite_false, Bool.false_eq_true, Bool.or_eq_false_iff] at h0
    have hsel : ∀ c, ctreePartition (ctreeSel (.node t₁ t₂ t₃) c)
        ⟨ctreeSel t' c, ctreeSel t'' c⟩ := by
      intro c et
      have := h (c :: et)
      simpa only [ctree_mem_sel] using this
    rw [ctreeSize_sel h0.1, ctreeSize_sel h0.2]
    simp only [ctreeSize, ih₁ (hsel c1), ih₂ (hsel c2), ih₃ (hsel c3)]
    omega
  | leaf lf _ =>
    have h0 := h []
    have hl : ctreeMem (.leaf lf) [] = true := by simp [ctreeMem]
    have hne : ∀ e et, ctreeMem t' (e :: et) = false ∧ ctreeMem t'' (e :: et) = false := by
      intro e et
      have := h (e :: et)
      simp only [ctreeMem, ctreeSub_leaf_cons, bne_self_eq_false, Bool.false_eq_true,
        ite_false, Bool.or_eq_false_iff] at this
      simpa [ctreeMem] using this
    rw [hl] at h0
    simp only [ite_true, beq_eq_false_iff_ne, ne_eq] at h0
    have key : ∀ u : Ctree, (∀ e et, ctreeMem u (e :: et) = false) →
        ctreeSize u = if ctreeMem u [] then 1 else 0 := by
      intro u hu
      cases u with
      | node t₁ t₂ t₃ =>
        simp only [ctreeMem, ctreeSub_node_nil, bne_self_eq_false, Bool.false_eq_true, ite_false]
        exact ctreeSize_eq_zero fun et => by
          rcases et with _ | ⟨e, et⟩
          · simp [ctreeMem]
          · exact hu e et
      | leaf => simp [ctreeSize, ctreeMem]
      | empty => rfl
    rw [show ctreeSize (.leaf lf) = 1 from rfl, key t' fun e et => (hne e et).1,
      key t'' fun e et => (hne e et).2]
    cases h₁ : ctreeMem t' [] <;> cases h₂ : ctreeMem t'' [] <;> simp_all
  | empty =>
    have hz : ∀ et, ctreeMem t' et = false ∧ ctreeMem t'' et = false := by
      intro et; have := h et; simpa using this
    rw [ctreeSize_eq_zero fun et => (hz et).1, ctreeSize_eq_zero fun et => (hz et).2]
    rfl

theorem ctree_size_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) (hs : ctreeSize t = 0) :
    t = .empty := by
  induction h generalizing t with
  | zero =>
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => simp [ctreeSize] at hs
    | empty => rfl
  | succ h ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨hne, h₁, h₂, h₃⟩ := ht
      simp only [ctreeSize, Nat.add_eq_zero_iff] at hs
      rw [ih h₁ hs.1, ih h₂ hs.2.1, ih h₃ hs.2.2] at hne
      simp [ctreeEmptyNode] at hne
    | leaf => simp [ctreeProper] at ht
    | empty => rfl

theorem ctree_max_size_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) :
    ctreeSize t ≤ 3 ^ h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => simp [ctreeSize]
    | empty => simp [ctreeSize]
  | succ h ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      have := ih h₁; have := ih h₂; have := ih h₃
      simp only [ctreeSize]
      omega
    | leaf => simp [ctreeProper] at ht
    | empty => simp [ctreeSize]

/-! ### The closure computation -/

/-- The type of closure approximations (Gonthier's local `ktc_fun`): from `ctu`, `ctr` and `gtu`,
a colour tree and a chromogram tree pair. -/
abbrev KtcFun := Ctree → Ctree → Gtree → Ctree × GtreePair

/-- **One closure step** (Gonthier's `ktc_step`): from an approximation `kr = (ctu, ⟨gtr, gtu⟩)`,
return `kr` if `ctu` or `gtr` is empty, `(empty, ⟨empty, empty⟩)` if `gtu` is empty, and
otherwise restrict `ctu` by the deleted chromograms `gtr`, obtaining `⟨ctu', ctr⟩`, and call
`closure ctu' (ctreeRotlr ctr) gtu`. -/
def ktcStep (h : ℕ) (closure : KtcFun) (kr : Ctree × GtreePair) : Ctree × GtreePair :=
  match kr with
  | (ctu, ⟨gtr, gtu⟩) =>
    if ctreeEmpty ctu then kr else
    if gtreeEmpty gtr then kr else
    if gtreeEmpty gtu then (.empty, emptyGtreePair) else
    match ctreeRestrict h ctu (.cons bstack0 gtr .nil) with
    | ⟨ctu', ctr⟩ => closure ctu' (ctreeRotlr ctr) gtu

/-- Gonthier's `ktc_step2c`: `ktcStep2c step closure ctu ctr gtu =
step (step (closure ctu ctr gtu))`. -/
def ktcStep2c (step : Ctree × GtreePair → Ctree × GtreePair) (closure : KtcFun) : KtcFun :=
  fun ctu ctr gtu => step (step (closure ctu ctr gtu))

/-- **Improved approximation** (Gonthier's `ktc_dostep2c`):
`ktcDostep2c h closure = ktcStep2c (ktcStep h closure) closure`. -/
def ktcDostep2c (h : ℕ) (closure : KtcFun) : KtcFun := ktcStep2c (ktcStep h closure) closure

/-- **The Kempe closure tree computation** (Gonthier's `Kempe_tree_closure`): at depth `0`,
`(ctu, gtreeRestrict gtu [(bstack0, ctr)])`; at depth `d + 1`, the improvement `ktcDostep2c` of
the computation at depth `d`, which performs up to `3 ^ d` restriction cycles. It computes the
largest subset of the traces and chromograms of `ctu` and `gtu` that is disjoint from `ctr`. -/
def kempeTreeClosure (h : ℕ) : ℕ → KtcFun
  | 0 => fun ctu ctr gtu => (ctu, gtreeRestrict gtu (.cons bstack0 ctr .nil))
  | d + 1 => ktcDostep2c h (kempeTreeClosure h d)

/-- **Valid closure states** (Gonthier's `Kempe_valid`): `ctu`, `ctr`, `gtr`, `gtu` are a valid
intermediate state of the closure computation for traces of length `h + 1` and the predicate `P`
when `ctu` is a proper tree of height `h + 1` whose multiplicity of each even trace is its number
of matches in `gtr` and `gtu` (and `0` for odd traces), every trace in `ctr` has length `h + 1`
and its completion is in the Kempe co-closure of `P`, `gtr` and `gtu` are disjoint subsets of the
initial chromogram tree, and every initial chromogram missing from `gtu` matches some trace whose
completion is in the Kempe co-closure of `P`. -/
structure KempeValid (h : ℕ) (P : Colseq → Prop) (ctu ctr : Ctree) (gtr gtu : Gtree) : Prop where
  /-- `ctu` is proper of height `h + 1`. -/
  proper : ctreeProper (h + 1) ctu
  /-- The multiplicities of `ctu` are the match counts of `gtr` and `gtu` on even traces. -/
  sub : ∀ et, ctreeSub ctu et =
    if evenTrace et then gtreeSub gtr bstack0 et + gtreeSub gtu bstack0 et else 0
  /-- The traces of `ctr` are in the Kempe co-closure of `P`. -/
  ctr_closure : ∀ et, ctreeMem ctr et = true →
    KempeCoclosure P (ctrace et) ∧ et.length = h + 1
  /-- `gtr` is disjoint from `gtu` and contained in the initial tree. -/
  gtr_spec : ∀ w, gtreeMem gtr w = true →
    gtreeMem gtu w = false ∧ initGtreeSpec (h + 1) w = true
  /-- `gtu` is contained in the initial tree. -/
  gtu_spec : ∀ w, gtreeMem gtu w = true → initGtreeSpec (h + 1) w = true
  /-- The initial chromograms missing from `gtu` match traces in the Kempe co-closure. -/
  closed : ∀ w, gtreeMem gtu w = false → initGtreeSpec (h + 1) w = true →
    ∃ et, KempeCoclosure P (ctrace et) ∧ matchpg bstack0 et w = true

/-- **Complete closure states** (Gonthier's `Kempe_complete`): the state is complete up to size
`sz` when either `ctu` has fewer than `sz` traces or `ctr` and `gtr` are empty, and every trace
`et` whose completion satisfies `P`, or one of whose normalised forms
`permt (edgeRot e) (etrace et)` is missing from `ctu`, either has its even form in `ctr` or matches
no chromogram of `gtu`. -/
def KempeComplete (P : Colseq → Prop) (sz : ℕ) (ctu ctr : Ctree) (gtr gtu : Gtree) :
    Prop :=
  (ctreeSize ctu < sz ∨ ctr = .empty ∧ ∀ w, gtreeMem gtr w = false) ∧
    ∀ et, (P (ctrace et) ∨ ∃ e, ctreeMem ctu (permt (edgeRot e) (etrace et)) = false) →
      ctreeMem ctr (etrace et) = true ∨ gtreeSub gtu bstack0 et = 0

/-! ### Correctness of the closure -/

private theorem kempeCoclosure_of {P : Colseq → Prop} {et : Colseq} (h : P et) :
    KempeCoclosure P et := fun _ _ h' => ⟨et, h, h'⟩

private theorem gtreeSub_ne_zero {t : Gtree} {bs : BitStack} {et : Colseq} :
    gtreeSub t bs et ≠ 0 ↔ ∃ w, gtreeMem t w = true ∧ matchpg bs et w = true :=
  match_countP _ _ _

private theorem gtreeSub_eq_zero {t : Gtree} {bs : BitStack} {et : Colseq} :
    gtreeSub t bs et = 0 ↔ ∀ w, gtreeMem t w = true → matchpg bs et w = false := by
  rw [← not_iff_not, ← ne_eq, gtreeSub_ne_zero]
  simp

private theorem gtreePairPartition_iff {t t₀ t₁ : Gtree} :
    gtreePairPartition t ⟨t₀, t₁⟩ ↔ ∀ w,
      (gtreeMem t w = true → (gtreeMem t₀ w = true ↔ gtreeMem t₁ w = false)) ∧
      (gtreeMem t w = false → gtreeMem t₀ w = false ∧ gtreeMem t₁ w = false) := by
  refine forall_congr' fun w => ?_
  cases gtreeMem t w <;> cases gtreeMem t₀ w <;> cases gtreeMem t₁ w <;> simp

private theorem ctreePartition_iff {t t₀ t₁ : Ctree} :
    ctreePartition t ⟨t₀, t₁⟩ ↔ ∀ et,
      (ctreeMem t et = true → (ctreeMem t₀ et = true ↔ ctreeMem t₁ et = false)) ∧
      (ctreeMem t et = false → ctreeMem t₀ et = false ∧ ctreeMem t₁ et = false) := by
  refine forall_congr' fun et => ?_
  cases ctreeMem t et <;> cases ctreeMem t₀ et <;> cases ctreeMem t₁ et <;> simp

private theorem length_permt (g : EdgePerm) (et : Colseq) : (permt g et).length = et.length :=
  List.length_map _

private theorem length_etrace (et : Colseq) : (etrace et).length = et.length :=
  length_permt _ _

private theorem even_etrace (et : Colseq) : evenTrace (etrace et) = true := by
  rw [evenTrace, ttail_etrace]; exact even_etail et

private theorem matchg_balanced_ctrace {et : Colseq} {w : Chromogram}
    (h : matchg [] (ctrace et) w = true) : gramBalanced 0 false w = true := by
  have := (matchg_balanced h).2
  rwa [sumt_ctrace] at this

/-- The base case of `kempeTreeClosure_correct`. -/
private theorem kempeTreeClosure_correct_zero (h : ℕ) (P : Colseq → Prop) (ctu ctr : Ctree)
    (gtu : Gtree) (hv : KempeValid h P ctu ctr .empty gtu) :
    KempeValid h P ctu .empty (gtreeRestrict gtu (.cons bstack0 ctr .nil)).fst
        (gtreeRestrict gtu (.cons bstack0 ctr .nil)).snd ∧
      ∀ sz, KempeComplete P (3 ^ 0 + sz) ctu ctr .empty gtu →
        KempeComplete P (sz + 1) ctu .empty (gtreeRestrict gtu (.cons bstack0 ctr .nil)).fst
          (gtreeRestrict gtu (.cons bstack0 ctr .nil)).snd := by
  have Pgt := gtree_restrict_partition gtu (.cons bstack0 ctr .nil)
  have Pgtr := gtree_mem0_restrict gtu (.cons bstack0 ctr .nil)
  generalize gtreeRestrict gtu (.cons bstack0 ctr .nil) = pt at Pgt Pgtr ⊢
  obtain ⟨gtr, gtu'⟩ := pt
  simp only [gtreePairSub] at Pgtr
  have hp := gtreePairPartition_iff.1 Pgt
  have hmem : ∀ w, gtrMem (.cons bstack0 ctr .nil) w = hasMatch bstack0 (ctreeMem ctr) w := by
    intro w; simp [gtrMem]
  refine ⟨⟨hv.proper, fun et => ?_, fun et h => by simp at h, fun w hw => ?_, fun w hw => ?_,
    fun w hw hs => ?_⟩, fun sz ⟨hsz, hcl⟩ => ⟨?_, fun et hP => ?_⟩⟩
  · rw [hv.sub et, gtree_sub_empty, Nat.zero_add, gtreeSub, gtreeSub, gtreeSub,
      match_count_partition Pgt]
  · have hgu : gtreeMem gtu w = true := by
      rw [Pgtr] at hw; simp only [Bool.and_eq_true] at hw; exact hw.1
    exact ⟨((hp w).1 hgu).1 hw, hv.gtu_spec w hgu⟩
  · have hgu : gtreeMem gtu w = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [((hp w).2 hc).2] at hw; exact absurd hw (by simp)
    exact hv.gtu_spec w hgu
  · cases hgu : gtreeMem gtu w
    · exact hv.closed w hgu hs
    · have hr : gtreeMem gtr w = true := ((hp w).1 hgu).2 hw
      rw [Pgtr, hgu, hmem] at hr
      obtain ⟨et, h1, h2⟩ := (has_matchP _ _ _).1 (by simpa using hr)
      exact ⟨et, (hv.ctr_closure et h1).1, h2⟩
  · rcases hsz with hsz | ⟨rfl, -⟩
    · left; omega
    · right
      refine ⟨rfl, fun w => ?_⟩
      rw [Pgtr, hmem]
      cases hm : hasMatch bstack0 (ctreeMem .empty) w
      · simp
      · obtain ⟨et, h1, -⟩ := (has_matchP _ _ _).1 hm; simp at h1
  · right
    rw [gtreeSub_eq_zero]
    intro w hw
    by_contra hm
    simp only [Bool.not_eq_false] at hm
    have hgu : gtreeMem gtu w = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [((hp w).2 hc).2] at hw; exact absurd hw (by simp)
    have hgr : gtreeMem gtr w = false := by
      have := ((hp w).1 hgu).1; cases h' : gtreeMem gtr w <;> simp_all
    rcases hcl et hP with hc | hc
    · have : gtreeMem gtr w = true := by
        rw [Pgtr, hgu, hmem]
        exact (has_matchP _ _ _).2 ⟨etrace et, hc, by rw [matchpg_etrace]; exact hm⟩
      simp_all
    · exact absurd hm (by rw [gtreeSub_eq_zero.1 hc w hgu]; simp)

/-- The restriction step of `kempeTreeClosure_correct`: restricting `ctu` by the removed
chromograms `gtr` gives a valid state for the remaining chromograms `gtu`, one size smaller. -/
private theorem kempe_restrict_step {h : ℕ} {P : Colseq → Prop} {ctu ctu' ctr : Ctree}
    {gtr gtu : Gtree} (hv : KempeValid h P ctu .empty gtr gtu)
    (hpr : ∀ b, ctreeProper (h + 1) (ctreePairSub ⟨ctu', ctr⟩ b))
    (hpart : ctreePartition ctu ⟨ctu', ctr⟩)
    (hsub : ∀ et, ctreeSub (ctreePairSub ⟨ctu', ctr⟩ false) et =
      ctreeSub ctu et - ctrSub (.cons bstack0 gtr .nil) et) :
    KempeValid h P ctu' (ctreeRotlr ctr) .empty gtu ∧
      ∀ sz, KempeComplete P (sz + 1) ctu .empty gtr gtu →
        KempeComplete P sz ctu' (ctreeRotlr ctr) .empty gtu := by
  have ctr_ok : ctreeProper (h + 1) ctr := hpr true
  have ctu'_ok : ctreeProper (h + 1) ctu' := hpr false
  have Dctu' : ∀ et, ctreeSub ctu' et =
      if evenTrace et then gtreeSub gtu bstack0 et else 0 := by
    intro et
    have := hsub et
    simp only [ctreePairSub, ctrSub, Nat.add_zero] at this
    rw [this, hv.sub]
    split <;> omega
  have hp := ctreePartition_iff.1 hpart
  constructor
  · refine ⟨ctu'_ok, fun et => by rw [Dctu', gtree_sub_empty, Nat.zero_add], fun et0 hm => ?_,
      fun w hw => by simp at hw, hv.gtu_spec, hv.closed⟩
    rw [ctree_mem_rotlr ctr_ok, Bool.or_eq_true] at hm
    obtain ⟨g, hg⟩ : ∃ g, ctreeMem ctr (permt g et0) = true :=
      hm.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    have hctu : ctreeMem ctu (permt g et0) = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [((hp _).2 hc).2] at hg
      exact absurd hg (by simp)
    have hctu' : ctreeMem ctu' (permt g et0) = false := by
      have := ((hp _).1 hctu).1
      cases h' : ctreeMem ctu' (permt g et0) <;> simp_all
    rw [ctreeMem_eq_false, Dctu'] at hctu'
    rw [ctreeMem_eq_true, hv.sub] at hctu
    have heven : evenTrace (permt g et0) = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hctu
    simp only [heven, ite_true] at hctu hctu'
    have hgr : gtreeSub gtr bstack0 (permt g et0) ≠ 0 := by omega
    obtain ⟨w, hw1, hw2⟩ := gtreeSub_ne_zero.1 hgr
    have hlen : (permt g et0).length = h + 1 := by
      have := (hv.gtr_spec w hw1).2
      simp only [initGtreeSpec, Bool.and_eq_true, beq_iff_eq] at this
      rw [← length_eq_of_matchpg hw2]; exact this.1
    refine ⟨fun P1 hP1 hP1et0 => ?_, by rw [← length_permt g]; exact hlen⟩
    have hP1et : P1 (ctrace (permt g et0)) := by
      rw [ctrace_permt]; exact (hP1 _ hP1et0).1 g
    obtain ⟨-, w', hw'm, hw'P⟩ := hP1 _ hP1et
    have hbal := matchg_balanced_ctrace hw'm
    have Dw := matchg_cgram hw'm
    have hbal1 : gramBalanced 0 false (cgram 0 false (w'.take (w'.length - 1))) = true := by
      rw [← Dw]; exact hbal
    have etMw1 : matchpg bstack0 (permt g et0) (w'.take (w'.length - 1)) = true := by
      rw [← matchg_pg _ _ hbal1, ← Dw]; exact hw'm
    cases hgw : gtreeMem gtu (w'.take (w'.length - 1))
    · have hs : initGtreeSpec (h + 1) (w'.take (w'.length - 1)) = true := by
        simp only [initGtreeSpec, Bool.and_eq_true, beq_iff_eq]
        exact ⟨(length_eq_of_matchpg etMw1).trans hlen, hbal1⟩
      obtain ⟨et1, hco, hm1⟩ := hv.closed _ hgw hs
      exact hco P1 hP1 (hw'P _ (by rw [Dw, matchg_pg et1 _ hbal1]; exact hm1))
    · exact absurd (gtreeSub_eq_zero.1 hctu' _ hgw) (by simp [etMw1])
  · rintro sz ⟨hsz, hcl⟩
    refine ⟨?_, fun et hP => ?_⟩
    · have hpsz := ctree_size_partition hpart
      rcases hsz with hsz | ⟨-, hgr⟩
      · by_cases h0 : ctreeSize ctr = 0
        · right
          rw [ctree_size_proper ctr_ok h0]
          exact ⟨rfl, fun w => gtree_mem_empty w⟩
        · left; omega
      · right
        have : ctr = .empty := by
          apply ctree_size_proper ctr_ok
          have h2 : ctreeSize ctu = ctreeSize ctu' + ctreeSize .empty := by
            apply ctree_size_partition
            rw [ctreePartition_iff]
            intro et
            have hg0 : gtreeSub gtr bstack0 et = 0 := match_count_0 hgr _ _
            have e1 : ctreeSub ctu et = ctreeSub ctu' et := by
              rw [hv.sub, Dctu', hg0, Nat.zero_add]
            simp [ctreeMem, e1]
          simp only [ctreeSize, Nat.add_zero] at h2
          omega
        subst this
        exact ⟨rfl, fun w => gtree_mem_empty w⟩
    · rcases hP with hP | ⟨e, he⟩
      · rcases hcl et (Or.inl hP) with h1 | h1
        · simp at h1
        · exact Or.inr h1
      · cases hct' : ctreeMem ctu' (etrace et)
        · right
          rw [gtreeSub_eq_zero]
          intro w hw
          by_contra hm
          simp only [Bool.not_eq_false] at hm
          have : ctreeMem ctu' (etrace et) = true := by
            rw [ctreeMem_eq_true, Dctu']
            simp only [even_etrace, ite_true]
            exact gtreeSub_ne_zero.2 ⟨w, hw, by rw [matchpg_etrace]; exact hm⟩
          simp_all
        · cases hct1 : ctreeMem ctu (permt (edgeRot e) (etrace et))
          · rcases hcl et (Or.inr ⟨e, hct1⟩) with h1 | h1
            · simp at h1
            · exact Or.inr h1
          · left
            have hctr1 : ctreeMem ctr (permt (edgeRot e) (etrace et)) = true := by
              have := ((hp _).1 hct1).1
              cases h' : ctreeMem ctr (permt (edgeRot e) (etrace et)) <;> simp_all
            have hctu0 : ctreeMem ctu (etrace et) = true := by
              by_contra hc
              simp only [Bool.not_eq_true] at hc
              rw [((hp _).2 hc).1] at hct'
              exact absurd hct' (by simp)
            have hctr0 : ctreeMem ctr (etrace et) = false := by
              have := ((hp _).1 hctu0).1
              cases h' : ctreeMem ctr (etrace et) <;> simp_all
            rw [ctree_mem_rotlr ctr_ok]
            cases e <;> simp_all [edgeRot]

/-- The closure state of a pair `(ctu, ⟨gtr, gtu⟩)` (Gonthier's local `ktr_prop` with
`Kempe_valid`). -/
private def ktrValid (h : ℕ) (P : Colseq → Prop) (kr : Ctree × GtreePair) : Prop :=
  KempeValid h P kr.1 .empty kr.2.fst kr.2.snd

/-- The closure state of a pair `(ctu, ⟨gtr, gtu⟩)` (Gonthier's local `ktr_prop` with
`Kempe_complete`). -/
private def ktrComplete (P : Colseq → Prop) (sz : ℕ) (kr : Ctree × GtreePair) : Prop :=
  KempeComplete P sz kr.1 .empty kr.2.fst kr.2.snd

private theorem ktcStep_correct {h d : ℕ} {P : Colseq → Prop} {ktc' : KtcFun}
    (ih : ∀ ctu ctr gtu, KempeValid h P ctu ctr .empty gtu →
      ktrValid h P (ktc' ctu ctr gtu) ∧
        ∀ sz, KempeComplete P (3 ^ d + sz) ctu ctr .empty gtu →
          ktrComplete P (sz + 1) (ktc' ctu ctr gtu))
    (ktr : Ctree × GtreePair) (hv : ktrValid h P ktr) :
    ktrValid h P (ktcStep h ktc' ktr) ∧
      ∀ sz, ktrComplete P (3 ^ d + (sz + 1)) ktr → ktrComplete P (sz + 1) (ktcStep h ktc' ktr) := by
  obtain ⟨ctu, ⟨gtr, gtu⟩⟩ := ktr
  simp only [ktrValid, ktrComplete] at hv ⊢
  by_cases hc : ctreeEmpty ctu = true
  · simp only [ktcStep, hc, ite_true]
    refine ⟨hv, fun sz ⟨_, hcl⟩ => ⟨Or.inl ?_, hcl⟩⟩
    rw [ctree_empty_eq hc]; simp [ctreeSize]
  by_cases hr : gtreeEmpty gtr = true
  · simp only [ktcStep, hc, hr, ite_true, ite_false, Bool.false_eq_true]
    refine ⟨hv, fun sz ⟨_, hcl⟩ => ⟨Or.inr ⟨rfl, ?_⟩, hcl⟩⟩
    rw [gtree_emptyP.1 hr]; exact gtree_mem_empty
  by_cases hu : gtreeEmpty gtu = true
  · simp only [ktcStep, hc, hr, hu, ite_true, ite_false, Bool.false_eq_true]
    have hgu := gtree_emptyP.1 hu
    subst hgu
    refine ⟨⟨trivial, fun et => by simp [emptyGtreePair], fun et h => by simp at h,
      fun w h => by simp [emptyGtreePair] at h, fun w h => by simp [emptyGtreePair] at h,
      fun w _ hs => hv.closed w (by simp) hs⟩,
      fun sz _ => ⟨Or.inl (by simp [ctreeSize]), fun et _ => Or.inr (by simp [emptyGtreePair])⟩⟩
  simp only [Bool.not_eq_true] at hc hr hu
  simp only [ktcStep, hc, hr, hu, Bool.false_eq_true, ite_false]
  have hcr := ctree_restrict_correct h ctu (.cons bstack0 gtr .nil) hv.proper
  generalize ctreeRestrict h ctu (.cons bstack0 gtr .nil) = pt at hcr ⊢
  obtain ⟨ctu', ctr⟩ := pt
  obtain ⟨hpr, hpart, hsub⟩ := hcr
  obtain ⟨gv, gf⟩ := kempe_restrict_step hv hpr hpart hsub
  obtain ⟨v, c⟩ := ih ctu' (ctreeRotlr ctr) gtu gv
  exact ⟨v, fun sz hk => c sz (gf _ (by rwa [show 3 ^ d + (sz + 1) = (3 ^ d + sz) + 1 by omega]
    at hk))⟩

/-- **Correctness of the closure** (Gonthier's `Kempe_tree_closure_correct`): if `ctu`, `ctr`,
`empty`, `gtu` is a valid state, then so is the result `(ctu', ⟨gtr', gtu'⟩)` of
`kempeTreeClosure h d ctu ctr gtu` (with `ctr` replaced by `empty`), and if the initial state is
complete up to size `3 ^ d + sz` then the result is complete up to size `sz + 1`. -/
theorem kempeTreeClosure_correct (h : ℕ) (P : Colseq → Prop) (d : ℕ) (ctu ctr : Ctree)
    (gtu : Gtree) (hv : KempeValid h P ctu ctr .empty gtu) :
    KempeValid h P (kempeTreeClosure h d ctu ctr gtu).1 .empty
        (kempeTreeClosure h d ctu ctr gtu).2.fst (kempeTreeClosure h d ctu ctr gtu).2.snd ∧
      ∀ sz, KempeComplete P (3 ^ d + sz) ctu ctr .empty gtu →
        KempeComplete P (sz + 1) (kempeTreeClosure h d ctu ctr gtu).1 .empty
          (kempeTreeClosure h d ctu ctr gtu).2.fst (kempeTreeClosure h d ctu ctr gtu).2.snd := by
  induction d generalizing ctu ctr gtu with
  | zero => exact kempeTreeClosure_correct_zero h P ctu ctr gtu hv
  | succ d ih =>
    have ih' : ∀ ctu ctr gtu, KempeValid h P ctu ctr .empty gtu →
        ktrValid h P (kempeTreeClosure h d ctu ctr gtu) ∧
          ∀ sz, KempeComplete P (3 ^ d + sz) ctu ctr .empty gtu →
            ktrComplete P (sz + 1) (kempeTreeClosure h d ctu ctr gtu) := ih
    obtain ⟨v₁, c₁⟩ := ih' ctu ctr gtu hv
    obtain ⟨v₂, c₂⟩ := ktcStep_correct ih' _ v₁
    obtain ⟨v₃, c₃⟩ := ktcStep_correct ih' _ v₂
    refine ⟨v₃, fun sz hk => c₃ sz (c₂ _ ?_)⟩
    have := c₁ (3 ^ d + (3 ^ d + sz)) (by
      rwa [show (3 : ℕ) ^ d + (3 ^ d + (3 ^ d + sz)) = 3 ^ (d + 1) + sz by
        rw [Nat.pow_succ]; omega])
    rwa [show (3 : ℕ) ^ d + (3 ^ d + sz) + 1 = 3 ^ d + ((3 ^ d + sz) + 1) by omega] at this

/-! ### Interpretation of the closure states -/

private theorem ctrace_etrace (et : Colseq) :
    ∃ g, ctrace (etrace et) = permt g (ctrace et) :=
  ⟨etracePerm et, ctrace_permt _ _⟩

/-- **Traces missing from a valid state** (Gonthier's `Kempe_validP`): if the state is valid, a
trace `et` of length `h + 1` whose even form is missing from `ctu` has its completion in the
Kempe co-closure of `P`. -/
theorem kempe_validP {h : ℕ} {P : Colseq → Prop} {ctu ctr : Ctree} {gtr gtu : Gtree}
    (hv : KempeValid h P ctu ctr gtr gtu) (et0 : Colseq) (hlen : et0.length = h + 1)
    (hmem : ctreeMem ctu (etrace et0) = false) : KempeCoclosure P (ctrace et0) := by
  intro P1 hP1 hP1et0
  have hP1et : P1 (ctrace (etrace et0)) := by
    obtain ⟨g, hg⟩ := ctrace_etrace et0
    rw [hg]; exact (hP1 _ hP1et0).1 g
  obtain ⟨-, w0, hw0m, hw0P⟩ := hP1 _ hP1et
  have hbal := matchg_balanced_ctrace hw0m
  have Dw0 := matchg_cgram hw0m
  have hbal1 : gramBalanced 0 false (cgram 0 false (w0.take (w0.length - 1))) = true := by
    rw [← Dw0]; exact hbal
  have etMw : matchpg bstack0 (etrace et0) (w0.take (w0.length - 1)) = true := by
    rw [← matchg_pg _ _ hbal1, ← Dw0]; exact hw0m
  cases hgw : gtreeMem gtu (w0.take (w0.length - 1))
  · have hs : initGtreeSpec (h + 1) (w0.take (w0.length - 1)) = true := by
      simp only [initGtreeSpec, Bool.and_eq_true, beq_iff_eq]
      exact ⟨(length_eq_of_matchpg etMw).trans ((length_etrace et0).trans hlen), hbal1⟩
    obtain ⟨et1, hco, hm1⟩ := hv.closed _ hgw hs
    exact hco P1 hP1 (hw0P _ (by rw [Dw0, matchg_pg et1 _ hbal1]; exact hm1))
  · exfalso
    have hsub : gtreeSub gtu bstack0 (etrace et0) ≠ 0 := gtreeSub_ne_zero.2 ⟨_, hgw, etMw⟩
    rw [ctreeMem_eq_false, hv.sub] at hmem
    simp only [even_etrace, ite_true] at hmem
    omega

/-- **Restricting a valid initial state** (Gonthier's `Kempe_valid_restrict`): a valid state with
no removed colourings stays valid when `ctr` holds traces of length `h + 1` whose completions
satisfy `P`. -/
theorem kempe_valid_restrict {h : ℕ} {P : Colseq → Prop} {ctr ctu : Ctree} {gtu gtr : Gtree}
    (hctr : ∀ et, ctreeMem ctr et = true → P (ctrace et) ∧ et.length = h + 1)
    (hv : KempeValid h P ctu .empty gtr gtu) : KempeValid h P ctu ctr gtr gtu :=
  { hv with
    ctr_closure := fun et het => ⟨kempeCoclosure_of (hctr et het).1, (hctr et het).2⟩ }

/-- **The initial state is valid** (Gonthier's `Kempe_valid_init`): the initial colour and
chromogram trees for traces of length `h + 1`, with nothing removed, are a valid state. -/
theorem kempe_valid_init (h : ℕ) (P : Colseq → Prop) :
    KempeValid h P (ctreeInitTree (h + 1)) .empty .empty (gtreeInitTree (h + 1)) := by
  have hmem : gtreeMem (gtreeInitTree (h + 1)) = initGtreeSpec (h + 1) :=
    funext (gtree_mem_init_tree (h + 1))
  refine ⟨ctree_init_tree_proper _, fun et => ?_, fun et het => by simp at het,
    fun w hw => by simp at hw, fun w hw => by rwa [← hmem], fun w hw hs => ?_⟩
  · rw [ctree_sub_init_tree, gtree_sub_empty, Nat.zero_add, gtreeSub, hmem,
      match_count_balanced]
    by_cases he : evenTrace et = true <;> simp [he]
  · rw [hmem] at hw; simp [hw] at hs

private theorem edgeRot_edgeRot (e c d : Color) (hc : c ≠ c0) :
    edgeRot (edgeRot e c) (edgeRot e d) = edgeRot c d := by
  revert e c d; decide

private theorem evenTrace_permt_edgeRot (e : Color) (et : Colseq) :
    evenTrace (permt (edgeRot e) et) = evenTrace et := by
  unfold evenTrace
  congr 1
  rcases et with _ | ⟨c, et⟩
  · rfl
  · have hp := properTrace_permt (edgeRot e) (c :: et)
    simp only [permt_cons] at hp
    simp only [ttail, permt_cons, hp]
    split
    · rename_i hpr
      have hc : c ≠ c0 := by simpa [properTrace, headColor] using hpr
      rw [permt_permt]
      exact List.map_congr_left fun d _ => edgeRot_edgeRot e c d hc
    · rfl

private theorem countCbit1_mod_two (l : Colseq) :
    countCbit1 l % 2 = (cbit1 (sumt l)).toNat := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : countCbit1 (c :: l) = (cbit1 c).toNat + countCbit1 l := rfl
    rw [hc, sumt_cons, cbit1_add]
    cases cbit1 c <;> cases hb : cbit1 (sumt l) <;> simp_all <;> omega

/-- **The initial state is complete** (Gonthier's `Kempe_complete_init`): if `ctr` contains the
even forms of all the traces whose completions satisfy `P`, the initial state is complete up to
size `3 ^ (h + 2)`. -/
theorem kempe_complete_init {h : ℕ} {P : Colseq → Prop} {ctr : Ctree}
    (hctr : ∀ et, P (ctrace et) → ctreeMem ctr (etrace et) = true) (gtr : Gtree) :
    KempeComplete P (3 ^ (h + 2)) (ctreeInitTree (h + 1)) ctr gtr (gtreeInitTree (h + 1)) := by
  refine ⟨Or.inl ?_, fun et hP => ?_⟩
  · have := ctree_max_size_proper (ctree_init_tree_proper (h + 1))
    have h3 : 3 ^ (h + 1) < 3 ^ (h + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rcases hP with hP | ⟨e, he⟩
  · exact Or.inl (hctr et hP)
  right
  rw [gtreeSub_eq_zero]
  intro w hw
  by_contra hm
  simp only [Bool.not_eq_false] at hm
  rw [gtree_mem_init_tree] at hw
  simp only [initGtreeSpec, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨hwl, hwb⟩ := hw
  have hmg : matchg [] (ctrace et) (cgram 0 false w) = true := by rw [matchg_pg _ _ hwb]; exact hm
  have hc0 := matchg_memc0 hmg
  set et' := permt (edgeRot e) (etrace et)
  have hl : et'.length = h + 1 := by
    rw [length_permt, length_etrace, ← length_eq_of_matchpg hm, hwl]
  have hc0' : c0 ∉ ctrace et' := by
    obtain ⟨g, hg⟩ := ctrace_etrace et
    rw [ctrace_permt, mem_c0_permt, hg, mem_c0_permt]; exact hc0
  have hev : evenTrace et' = true := by rw [evenTrace_permt_edgeRot]; exact even_etrace et
  have hpos : 0 < dyck (countCbit1 (ctrace et')) := by
    have := countCbit1_mod_two (ctrace et')
    rw [sumt_ctrace] at this
    have hk : countCbit1 (ctrace et') = 2 * (countCbit1 (ctrace et') / 2) := by
      simp [cbit1] at this; omega
    rw [hk]; exact even_dyck_pos _
  rw [ctreeMem_eq_false, ctree_sub_init_tree] at he
  simp only [hl, hc0', hev, not_false_eq_true, and_self, ite_true] at he
  omega

private theorem gtreeSub_etrace_ne_zero (t : Gtree) (et : Colseq) :
    gtreeSub t bstack0 (etrace et) ≠ 0 ↔ gtreeSub t bstack0 et ≠ 0 := by
  simp only [gtreeSub_ne_zero, matchpg_etrace]

private theorem gtreeSub_flip_ne_zero (t : Gtree) (et : Colseq) :
    gtreeSub t bstack0 (permt e132 et) ≠ 0 ↔ gtreeSub t bstack0 et ≠ 0 := by
  simp only [gtreeSub_ne_zero, matchpg_flip]

private theorem perm_rot_or_flip (g : EdgePerm) :
    ∃ e : Color, (∀ c, edgeRot e c = g c) ∨ (∀ c, edgeRot e c = e132 (g c)) := by
  revert g; decide

private theorem etracePerm_invol (et : Colseq) (c : Color) :
    etracePerm et (etracePerm et c) = c := by
  rcases etracePerm_eq et with h | h <;> rw [h] <;> cases c <;> rfl

private theorem eq_ctrace_of_sumt {cet : Colseq} (hne : cet ≠ []) (hs : sumt cet = c0) :
    ∃ et, cet = ctrace et := by
  refine ⟨cet.dropLast, ?_⟩
  have hsplit := (List.dropLast_append_getLast hne).symm
  conv_lhs => rw [hsplit]
  unfold ctrace
  congr 2
  rw [hsplit, sumt_append] at hs
  simp only [sumt_cons, sumt_nil, add_zero] at hs
  exact ((add_eq_zero_iff_eq _ _).1 hs).symm

private theorem cgram_ne_nil (d : ℕ) (b : Bool) (w : Chromogram) : cgram d b w ≠ [] := by
  cases w with
  | nil => simp [cgram]
  | cons s w => cases s <;> simp [cgram]

/-- **Traces missing from a complete state** (Gonthier's `Kempe_completeP`): if the state is valid
and complete up to size `1`, a trace `et` of length `h + 1` has its completion in the Kempe
co-closure of `P` exactly when its even form is missing from `ctu`. -/
theorem kempe_completeP {h : ℕ} {P : Colseq → Prop} {ctu ctr : Ctree} {gtr gtu : Gtree}
    (hv : KempeValid h P ctu ctr gtr gtu) (hc : KempeComplete P 1 ctu ctr gtr gtu)
    (et0 : Colseq) (hlen : et0.length = h + 1) :
    KempeCoclosure P (ctrace et0) ↔ ctreeMem ctu (etrace et0) = false := by
  refine ⟨fun clPet0 => ?_, kempe_validP hv et0 hlen⟩
  by_contra hne
  have ctu_et0 : ctreeMem ctu (etrace et0) = true := by simpa using hne
  obtain ⟨hsz, hcl⟩ := hc
  obtain ⟨hctr, hgr⟩ : ctr = .empty ∧ ∀ w, gtreeMem gtr w = false := by
    rcases hsz with hsz | hr
    · have hz := ctree_size_proper hv.proper (by omega)
      subst hz
      simp at ctu_et0
    · exact hr
  subst hctr
  have hgr0 : ∀ et, gtreeSub gtr bstack0 et = 0 := fun et => match_count_0 hgr _ _
  have Dctu : ∀ et, ctreeSub ctu et =
      if evenTrace et then gtreeSub gtu bstack0 et else 0 := by
    intro et; rw [hv.sub, hgr0, Nat.zero_add]
  have memE : ∀ et, ctreeMem ctu (etrace et) = true ↔ gtreeSub gtu bstack0 et ≠ 0 := by
    intro et
    rw [ctreeMem_eq_true, Dctu]
    simp only [even_etrace, ite_true]
    exact gtreeSub_etrace_ne_zero _ _
  have ctu0 : ∀ et, gtreeSub gtu bstack0 et = 0 → ctreeMem ctu et = false := by
    intro et h0; rw [ctreeMem_eq_false, Dctu, h0]; simp
  have hcl' : ∀ et, (P (ctrace et) ∨ ∃ e, ctreeMem ctu (permt (edgeRot e) (etrace et)) = false) →
      gtreeSub gtu bstack0 et = 0 := by
    intro et h1
    rcases hcl et h1 with h2 | h2
    · simp at h2
    · exact h2
  have ctu132 : ∀ et, ctreeMem ctu (permt e132 (etrace et)) = true →
      ctreeMem ctu (etrace et) = true := by
    intro et h1
    rw [memE]
    intro h0
    have h2 : gtreeSub gtu bstack0 (permt e132 (etrace et)) = 0 := by
      by_contra h3
      exact ((gtreeSub_etrace_ne_zero _ _).1 ((gtreeSub_flip_ne_zero _ _).1 h3)) h0
    rw [ctu0 _ h2] at h1
    exact absurd h1 (by simp)
  have Pctue : ∀ x, ctreeMem ctu (etrace x) =
      (ctreeMem ctu x || ctreeMem ctu (permt e132 x)) := by
    intro x
    have h132 := ctu132 x
    rcases etracePerm_eq x with hp | hp
    · have hx : etrace x = x := by unfold etrace; rw [hp, permt_id]
      rw [hx] at h132 ⊢
      cases h1 : ctreeMem ctu x <;> cases h2 : ctreeMem ctu (permt e132 x) <;> simp_all
    · have hx : etrace x = permt e132 x := by unfold etrace; rw [hp]
      rw [hx, etrace_id] at h132
      rw [hx]
      cases h1 : ctreeMem ctu x <;> cases h2 : ctreeMem ctu (permt e132 x) <;> simp_all
  let T : Colseq → Prop := fun cet => ∃ et, cet = ctrace et ∧ ctreeMem ctu (etrace et) = true
  have hT : KempeClosed T := by
    rintro cet ⟨et, rfl, ct_et2⟩
    refine ⟨fun g => ?_, ?_⟩
    · refine ⟨permt g et, (ctrace_permt g et).symm, ?_⟩
      by_contra hne2
      simp only [Bool.not_eq_true] at hne2
      rw [Pctue, Bool.or_eq_false_iff] at hne2
      obtain ⟨g', hg'⟩ := EdgePerm.exists_comp g (etracePerm et)
      have hx : permt g et = permt g' (etrace et) := by
        unfold etrace
        rw [permt_permt]
        exact List.map_congr_left fun c _ => by rw [hg', etracePerm_invol]
      obtain ⟨e, he⟩ := perm_rot_or_flip g'
      have hmiss : ctreeMem ctu (permt (edgeRot e) (etrace et)) = false := by
        rcases he with he | he
        · rw [show permt (edgeRot e) (etrace et) = permt g' (etrace et) from
            List.map_congr_left fun c _ => he c, ← hx]
          exact hne2.1
        · rw [show permt (edgeRot e) (etrace et) = permt e132 (permt g' (etrace et)) by
            rw [permt_permt]; exact List.map_congr_left fun c _ => he c, ← hx]
          exact hne2.2
      exact (memE et).1 ct_et2 (hcl' et (Or.inr ⟨e, hmiss⟩))
    · obtain ⟨w, hw, hwm⟩ := gtreeSub_ne_zero.1 ((memE et).1 ct_et2)
      have hbal : gramBalanced 0 false (cgram 0 false w) = true := by
        have := hv.gtu_spec w hw
        simp only [initGtreeSpec, Bool.and_eq_true] at this
        exact this.2
      refine ⟨cgram 0 false w, by rw [matchg_pg _ _ hbal]; exact hwm, fun cet1 hm1 => ?_⟩
      have hs1 := balanced_sumt0 hbal hm1
      have hne1 : cet1 ≠ [] := by
        rintro rfl
        have := length_eq_of_matchg hm1
        simp only [List.length_nil, List.length_eq_zero_iff] at this
        exact cgram_ne_nil _ _ _ this
      obtain ⟨et1, rfl⟩ := eq_ctrace_of_sumt hne1 hs1
      exact ⟨et1, rfl, (memE et1).2
        (gtreeSub_ne_zero.2 ⟨w, hw, by rw [← matchg_pg _ _ hbal]; exact hm1⟩)⟩
  obtain ⟨cet, hPc, et, rfl, hct⟩ := clPet0 T hT ⟨et0, rfl, ctu_et0⟩
  exact (memE et).1 hct (hcl' et (Or.inl hPc))

/-! ### Picking a common trace (from `birkhoff.v`) -/

/-- **Picking a trace** (Gonthier's `ctree_pick_rev_rec`): `ctreePickRevRec et e t' t` searches the
leaves of `t`, accumulating the reversed path `et` and its colour sum `e`; at a leaf it returns
`e :: et` (a complete trace, since `e = sumt et`) when `ctreeMem t' (etrace (belast e et))`, and
`[]` otherwise; on a node it returns the first nonempty result of the `c1`, `c2`, `c3`
subtrees. -/
def ctreePickRevRec : Colseq → Color → Ctree → Ctree → Colseq
  | et, e, t', .leaf _ => if ctreeMem t' (etrace (belast e et)) then e :: et else []
  | et, e, t', .node t₁ t₂ t₃ =>
    match ctreePickRevRec (c1 :: et) (e + c1) t' t₁ with
    | e' :: et' => e' :: et'
    | [] =>
      match ctreePickRevRec (c2 :: et) (e + c2) t' t₂ with
      | e' :: et' => e' :: et'
      | [] => ctreePickRevRec (c3 :: et) (e + c3) t' t₃
  | _, _, _, .empty => []
termination_by structural _ _ _ t => t

/-- **A common trace** (Gonthier's `ctree_pick_rev`):
`ctreePickRev t' t = ctreePickRevRec [] c0 t' t`, a complete trace `e :: et` such that `et.reverse`
leads to a leaf of `t` and whose even partial trace `etrace (belast e et)` is in `t'`, or `[]` if
there is none. -/
def ctreePickRev (t' t : Ctree) : Colseq := ctreePickRevRec [] c0 t' t

private theorem pick_match_eq (x y : Colseq) :
    (match x with
      | e' :: et' => e' :: et'
      | [] => y) = if x = [] then y else x := by
  cases x <;> simp

theorem sumt_ctree_pick_rev (t t' : Ctree) : sumt (ctreePickRev t t') = c0 := by
  suffices h : ∀ (t' : Ctree) (et : Colseq) (e : Color), e + sumt et = c0 →
      sumt (ctreePickRevRec et e t t') = c0 from h t' [] c0 rfl
  intro t'
  induction t' with
  | node t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    intro et e he
    have hk : ∀ c, (e + c) + sumt (c :: et) = c0 := fun c => by
      rw [sumt_cons, add_assoc, ← add_assoc c c, add_self, zero_add]; exact he
    simp only [ctreePickRevRec, pick_match_eq]
    split_ifs
    · exact ih₃ _ _ (hk c3)
    · exact ih₂ _ _ (hk c2)
    · exact ih₁ _ _ (hk c1)
  | leaf lf _ =>
    intro et e he
    simp only [ctreePickRevRec]
    split
    · rw [sumt_cons]; exact he
    · rfl
  | empty => intro _ _ _; rfl

theorem size_ctree_pick_rev {h : ℕ} (t t' : Ctree) (ht' : ctreeProper h t') :
    (ctreePickRev t t').length = 0 ∨ (ctreePickRev t t').length = h + 1 := by
  suffices H : ∀ (n : ℕ) (t' : Ctree) (et : Colseq) (e : Color), ctreeProper n t' →
      et.length + n = h → (ctreePickRevRec et e t t').length = 0 ∨
        (ctreePickRevRec et e t t').length = h + 1 from H h t' [] c0 ht' (by simp)
  intro n
  induction n with
  | zero =>
    intro t' et e ht hl
    cases t' with
    | node => simp [ctreeProper] at ht
    | leaf =>
      simp only [ctreePickRevRec]
      split
      · right; simp; omega
      · left; rfl
    | empty => left; rfl
  | succ n ih =>
    intro t' et e ht hl
    cases t' with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      have hl' : ∀ c : Color, (c :: et).length + n = h := fun c => by simp; omega
      simp only [ctreePickRevRec, pick_match_eq]
      split_ifs
      · exact ih _ _ _ h₃ (hl' c3)
      · exact ih _ _ _ h₂ (hl' c2)
      · exact ih _ _ _ h₁ (hl' c1)
    | leaf => simp [ctreeProper] at ht
    | empty => left; rfl

/-! ### The Kempe tree of a configuration -/

/-- **The Kempe tree of a configuration** (Gonthier's `Kempe_tree`): for a program with ring size
`h + 2`, the colour tree left by `kempeTreeClosure h (h + 2)` from the initial trees of height
`h + 1` with the colouring tree `cpcolor cp` removed; `empty` for ring sizes below `2`. -/
def kempeTree (cp : Cprog) : Ctree :=
  match cprsize cp with
  | h + 2 =>
    (kempeTreeClosure h (h + 2) (ctreeInitTree (h + 1)) (cpcolor cp) (gtreeInitTree (h + 1))).1
  | _ => .empty

private theorem matchg_c0 (lb : List Bool) (et : Colseq) (w : Chromogram) :
    matchg lb (c0 :: et) w = false := by
  cases w with
  | nil => cases lb <;> simp [matchg]
  | cons s w => cases s <;> cases lb <;> simp [matchg]

private theorem rotr1_rcons (l : Colseq) (c : Color) : rotr 1 (l ++ [c]) = c :: l := by
  simp [rotr, rot]

private theorem rotr1_rot1 (L : Colseq) (h : 1 ≤ L.length) : rotr 1 (rot 1 L) = L := by
  rcases L with _ | ⟨a, L⟩
  · simp at h
  · simp only [rot, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
    exact rotr1_rcons L a

/-- **The Kempe tree** (Gonthier's `Kempe_treeP`): for a partial trace `et` of length
`cprsize cp - 1`, the completion `ctrace et` is in the Kempe co-closure of the ring traces of the
rotated ring `rot 1 (cpring (cpmap cp))` exactly when `etrace et` is not in `kempeTree cp`. -/
theorem kempe_treeP (cp : Cprog) (et : Colseq) (hlen : et.length = cprsize cp - 1) :
    KempeCoclosure (Hypermap.RingTrace (rot 1 ((cpmap cp).map.cpring (cpmap cp).pt)))
        (ctrace et) ↔ ctreeMem (kempeTree cp) (etrace et) = false := by
  set ring := (cpmap cp).map.cpring (cpmap cp).pt
  set P : Colseq → Prop := Hypermap.RingTrace (rot 1 ring)
  have hsz : ring.length = cprsize cp := Hypermap.size_ring_cpmap cp
  unfold kempeTree
  rcases hc : cprsize cp with _ | _ | h
  · exact absurd (hsz.trans hc) (by simpa [ring] using
      (Nat.pos_iff_ne_zero.1 (Hypermap.length_cpring_pos _ _)))
  · rw [hc] at hlen
    obtain rfl : et = [] := List.eq_nil_of_length_eq_zero hlen
    simp only [ctreeMem_empty, iff_true]
    intro P' hP' h'
    obtain ⟨_, w, hw, _⟩ := hP' _ h'
    rw [show ctrace ([] : Colseq) = [c0] from rfl, matchg_c0] at hw
    exact absurd hw (by decide)
  · rw [hc] at hlen
    have hctr : ∀ et₁, ctreeMem (cpcolor cp) et₁ = true →
        P (ctrace et₁) ∧ et₁.length = h + 1 := by
      intro et₁ h₁
      obtain ⟨_, k, hk, hkt⟩ := (ctree_mem_cpcolor cp et₁).1 h₁
      refine ⟨⟨k, hk, ?_⟩, ?_⟩
      · rw [map_rot, trace_rot', ← hkt, ctrace]
        simp [rot]
      · have := congrArg List.length hkt
        have hsz' : ((cpmap cp).map.cpring (cpmap cp).pt).length = h + 2 := hsz.trans hc
        simp only [List.length_cons, length_trace, List.length_map, hsz'] at this
        omega
    have hv := kempe_valid_restrict hctr (kempe_valid_init h P)
    have hctr' : ∀ et₁, P (ctrace et₁) → ctreeMem (cpcolor cp) (etrace et₁) = true := by
      rintro et₁ ⟨k, hk, hkt⟩
      rw [ctree_mem_cpcolor]
      refine ⟨even_etrace et₁, (etracePerm et₁ : Color → Color) ∘ k,
        hk.comp (permc_injective _), ?_⟩
      have h₁ : trace (ring.map k) = sumt et₁ :: et₁ := by
        have hl : 1 ≤ (trace (ring.map k)).length := by simp [hsz, hc]
        have e := congrArg (rotr 1) hkt
        rw [map_rot, trace_rot', rotr1_rot1 _ hl, ctrace, rotr1_rcons] at e
        exact e.symm
      rw [← List.map_map]
      change _ = trace (permt (etracePerm et₁) (ring.map k))
      rw [trace_permt, h₁, permt_cons, etrace, sumt_permt]
    obtain ⟨hv', hc'⟩ := kempeTreeClosure_correct h P (h + 2) _ _ _ hv
    have hcomp := hc' 0 (kempe_complete_init hctr' .empty)
    exact kempe_completeP hv' hcomp et hlen

end MetaMathlibExt.FourColor
