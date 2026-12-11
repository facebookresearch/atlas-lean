/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcolor.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.CTree
public import MathlibExt.Combinatorics.FourColor.CpTraces
public import MathlibExt.Combinatorics.FourColor.CfMapLemmas
public import MathlibExt.Combinatorics.FourColor.Coloring

/-!
# Colouring trees of configurations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcolor.v`).

The set of ring colourings of a configuration is computed directly from its construction program:
`cpcolor cp` is the colour tree storing the even partial ring traces of the colourings of the map
built by `cp`. The computation iterates over the equivalence classes of colourings with the
functional `cpcolor1`, one construction step at a time, and stores each resulting ring trace with
`cpbranch`.

The traces stored in `cpcolor cp` are exactly the even partial traces `et` with `sumt et :: et`
in `progTraces cp`, the trace set obtained by applying the trace transformer of each step to the
traces of the base map (`ctree_mem_cpcolor_progTraces`). For each construction step, the ring
traces of the new map are the transformed ring traces of the old one (`ringTraceSet_ecpR`, …,
`ringTraceSet_ecpA`), so `progTraces cp` is the set of ring traces of `cpmap cp`
(`ringTraceSet_cpmap`), which gives Gonthier's `ctree_mem_cpcolor`.

## Main definitions

* `MetaMathlibExt.FourColor.cpbranch et`: the tree containing exactly `etail (behead et)`.
* `MetaMathlibExt.FourColor.cpcolor1 s f et`: the union of the trees `f et'` over the traces `et'`
  produced from `et` by the step `s`.
* `MetaMathlibExt.FourColor.cpcolor0`, `MetaMathlibExt.FourColor.cpcolor`: the colouring tree of a
  program, with symmetry reductions for the first steps.

## Main statements

* `MetaMathlibExt.FourColor.cpbranch_spec`: `cpbranch et = ctreeOfTtail (etail et.tail)`.
* `MetaMathlibExt.FourColor.cpcolor_proper`: `cpcolor cp` is proper of height `cprsize cp - 1`.
* `MetaMathlibExt.FourColor.ctree_mem_cpcolor_progTraces`: the traces of `cpcolor cp`.
* `MetaMathlibExt.FourColor.ringTraceSet_cpmap`: the ring traces of `cpmap cp` are
  `progTraces cp`.
* `MetaMathlibExt.FourColor.ctree_mem_cpcolor`: the traces of `cpcolor cp` are the even partial
  ring traces of `cpmap cp`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `cfcbr2`, `cfcbr1`, `ctree_cons_perm` | `cfcbr2`, `cfcbr1`, `ctreeConsPerm` |
| `cpbranch`, `cpcolor1`, `cpcolor0`, `cpcolor` | `cpbranch`, `cpcolor1`, `cpcolor0`, `cpcolor` |
| `cpbranch_spec`, `cpcolor_proper` | `cpbranch_spec`, `cpcolor_proper` |
| `ctree_mem_cpcolor` | `ctree_mem_cpcolor`, `ctree_mem_cpcolor_progTraces` |
| `memc0_trace_cpring` | `Hypermap.memc0_trace_cpring` |
| `cpcolor1R_correct`, `cpcolor1R'_correct` | `ringTraceSet_ecpR`, `ringTraceSet_ecpR'` |
| `cpcolor1U_correct`, `cpcolor1K_correct` | `ringTraceSet_ecpU`, `ringTraceSet_ecpK` |
| `cpcolor1_correct` (`Y`, `H` cases) | `ringTraceSet_ecpY`, `ringTraceSet_ecpH` |
| `cpcolor1A_correct` | `ringTraceSet_ecpA` |
| `cpcolor1_correct`, `cpcolor0_correct` | `ringTraceSet_cpmap` |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-! ### Tree branches -/

/-- Gonthier's `cfcbr2`: `cfcbr2 h [e₁, …, eₙ] = h e₁ (… (h eₙ ctreeSimpleLeaf))`. -/
def cfcbr2 (h : Color → Ctree → Ctree) : Colseq → Ctree
  | e :: et => h e (cfcbr2 h et)
  | [] => ctreeSimpleLeaf

/-- Gonthier's `ctree_cons_perm`: `ctreeConsPerm g c = ctreeConsE (g c)`, the single-branch node
for the colour `g c`. -/
def ctreeConsPerm (g : Color → Color) (c : Color) : Ctree → Ctree := ctreeConsE (g c)

/-- Gonthier's `cfcbr1`: the tree of the normalised even form of `map g et`, built while `g e`
is `c1` (`ctreeCons1`), and switching to `cfcbr2 (ctreeConsPerm g)` or
`cfcbr2 (ctreeConsPerm (e132 ∘ g))` at the first `g e = c2` or `g e = c3`; `empty` at a `c0`. -/
def cfcbr1 (g : Color → Color) : Colseq → Ctree
  | e :: et =>
    match g e with
    | c0 => .empty
    | c1 => ctreeCons1 (cfcbr1 g et)
    | c2 => ctreeCons2 (cfcbr2 (ctreeConsPerm g) et)
    | c3 => ctreeCons2 (cfcbr2 (ctreeConsPerm fun c => e132 (g c)) et)
  | [] => ctreeSimpleLeaf

/-- **Tree branch of a ring trace** (Gonthier's `cpbranch`): for a full trace `e₀ :: e₁ :: et`
with `e₁ ≠ c0`, `cfcbr1 (edgeRot e₁) et`, the tree containing exactly the normalised even tail
`etail (e₁ :: et)`; `empty` otherwise. -/
def cpbranch : Colseq → Ctree
  | _ :: e :: et =>
    match e with
    | c0 => .empty
    | _ => cfcbr1 (edgeRot e) et
  | _ => .empty

/-- **One construction step** (Gonthier's `cpcolor1`): `cpcolor1 s f et` is the union of the
trees `f et'` over the ring traces `et'` of the map built by `s` that are induced by a colouring
inducing `et` on the map before the step (the traces `cpcolor1Step s et`): `f (rot n et)` for
`r n`; `f (rotr 1 et)` for `r'` (`empty` if `|et| ≤ 1`); the union of the `f ([c, c] ++ et)` for
`u`; `f ((e₁ + e₂) :: et')` for `k` on `e₁ :: e₂ :: et'` with `e₁ ≠ e₂`; the union of
`f ([e231 e₁, e312 e₁] ++ et')` and `f ([e312 e₁, e231 e₁] ++ et')` for `y` on `e₁ :: et'`; for `h`
on `e₁ :: e₂ :: et'`, the union of the `f ([c, c] ++ et')`, `c ∈ {e231 e₁, e312 e₁}`, if
`e₁ = e₂`, and `f ([e₂, e₁] ++ et')` otherwise; for `a` on `e₁ :: e₁ :: et'`, `f et'` (`f et` if
`et' = []`); and `empty` otherwise. -/
def cpcolor1 (s : CpStep) (f : Colseq → Ctree) (et : Colseq) : Ctree :=
  match s, et with
  | .r n, _ => f (rot n et)
  | .r', _ => if et.length ≤ 1 then .empty else f (rotr 1 et)
  | .u, _ => ctreeUnion (f (c1 :: c1 :: et)) (ctreeUnion (f (c2 :: c2 :: et)) (f (c3 :: c3 :: et)))
  | .k, e₁ :: e₂ :: et' => if e₁ = e₂ then .empty else f ((e₁ + e₂) :: et')
  | .y, e₁ :: et' => ctreeUnion (f (e231 e₁ :: e312 e₁ :: et')) (f (e312 e₁ :: e231 e₁ :: et'))
  | .h, e₁ :: e₂ :: et' =>
    if e₁ = e₂ then ctreeUnion (f (e231 e₁ :: e231 e₁ :: et')) (f (e312 e₁ :: e312 e₁ :: et'))
    else f (e₂ :: e₁ :: et')
  | .a, e₁ :: e₂ :: et' => if e₁ = e₂ then f (if et' = [] then et else et') else .empty
  | _, _ => .empty

/-- **The colouring tree of a reversed program** (Gonthier's `cpcolor0`): `foldr cpcolor1 cpbranch`
started from the trace `[c1, c1]` of the base map, with the symmetry reductions: initial `r n`
steps are skipped, an initial `y` starts from `[c1, c2, c3]` only, and an initial `u` from
`[c1, c1, c2, c2]` and `[c1, c1, c1, c1]` only. -/
def cpcolor0 : Cprog → Ctree
  | .r _ :: cp => cpcolor0 cp
  | .y :: cp => cp.foldr cpcolor1 cpbranch [c1, c2, c3]
  | .u :: cp =>
    ctreeUnion (cp.foldr cpcolor1 cpbranch [c1, c1, c2, c2])
      (cp.foldr cpcolor1 cpbranch [c1, c1, c1, c1])
  | cp => cp.foldr cpcolor1 cpbranch [c1, c1]

/-- **The colouring tree of a program** (Gonthier's `cpcolor`):
`cpcolor cp = ctreeConsRot (cpcolor0 cp.reverse)`, the tree storing the even partial ring traces of
the colourings of the map built by `cp`. -/
def cpcolor (cp : Cprog) : Ctree := ctreeConsRot (cpcolor0 cp.reverse)

/-! ### The branch constructor -/

private theorem cfcbr2_perm (g : Color → Color) (et : Colseq) :
    cfcbr2 (ctreeConsPerm g) et = ctreeOfTtail (et.map g) := by
  induction et with
  | nil => rfl
  | cons e et ih => simp only [cfcbr2, ctreeConsPerm, ih, List.map_cons]; rfl

private theorem evenTail_cons_c1 (l : Colseq) : evenTail (c1 :: l) = evenTail l := rfl

private theorem cfcbr1_spec (g : EdgePerm) (et : Colseq) :
    cfcbr1 g et = ctreeOfTtail (permt (if evenTail (permt g et) then e123 else e132)
      (permt g et)) := by
  induction et with
  | nil => rfl
  | cons e et ih =>
    simp only [cfcbr1, permt_cons]
    split
    · rename_i hge
      simp only [hge, ctreeOfTtail, List.foldr_cons]
      split <;> simp [ctreeConsE, ctreeCons0, permc]
    · rename_i hge
      rw [ih]
      simp only [hge, evenTail_cons_c1, ctreeOfTtail, List.foldr_cons]
      split <;> rfl
    · rename_i hge
      have hev : evenTail (c2 :: permt g et) = true := rfl
      simp only [hge, hev, ite_true, permt_id, cfcbr2_perm]
      rfl
    · rename_i hge
      have hev : evenTail (c3 :: permt g et) = false := rfl
      simp only [hge, hev, cfcbr2_perm, Bool.false_eq_true, ite_false, permt_permt]
      rfl

/-- **The branch constructor** (Gonthier's `cpbranch_spec`):
`cpbranch et = ctreeOfTtail (etail et.tail)`. -/
theorem cpbranch_spec (et : Colseq) : cpbranch et = ctreeOfTtail (etail et.tail) := by
  rcases et with _ | ⟨e₀, _ | ⟨e₁, et⟩⟩
  · rfl
  · rfl
  · simp only [List.tail_cons]
    cases e₁ with
    | c0 => rfl
    | _ =>
      simp only [cpbranch, etail, etracePerm, evenTrace, ttail, properTrace, headColor]
      simp only [List.headD_cons, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
      rw [cfcbr1_spec]

/-! ### One step -/

/-- The ring size after a step (the step clauses of Gonthier's `cprsize`): `+ 1` for `y`, `+ 2` for
`u`, `(L - 2) + 1` for `k`, `sub2ifgt2 L` for `a`, and `L` otherwise. -/
def stepLen : CpStep → ℕ → ℕ
  | .y, L => L + 1
  | .u, L => L + 2
  | .k, L => (L - 2) + 1
  | .a, L => sub2ifgt2 L
  | _, L => L

theorem cprsize_cons (s : CpStep) (cp : Cprog) : cprsize (s :: cp) = stepLen s (cprsize cp) := by
  cases s <;> rfl

private theorem length_rotr {α : Type*} (n : ℕ) (l : List α) : (rotr n l).length = l.length :=
  length_rot _ _

theorem length_of_mem_cpcolor1Step {s : CpStep} {et et' : Colseq}
    (h : et' ∈ cpcolor1Step s et) : et'.length = stepLen s et.length := by
  cases s with
  | r n => simp only [cpcolor1Step, List.mem_singleton] at h; subst h; exact length_rot _ _
  | r' =>
    simp only [cpcolor1Step] at h
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; exact length_rotr _ _
  | u => simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl <;> rfl
  | k =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at h
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; simp [stepLen]
  | y =>
    rcases et with _ | ⟨e₁, et⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [stepLen]
  | h =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [stepLen]
    · simp only [List.mem_singleton] at h; subst h; simp [stepLen]
  | a =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h
      split
      · rename_i he; subst he; rfl
      · rename_i he
        obtain ⟨e₃, et, rfl⟩ := List.exists_cons_of_ne_nil he
        simp [stepLen, sub2ifgt2]
    · simp at h

/-- The tree computed by one step from trees of uniform heights: properness and membership. -/
theorem cpcolor1_spec (s : CpStep) {g : Colseq → Ctree} {H : ℕ → ℕ}
    (hg : ∀ et, ctreeProper (H et.length) (g et)) (et : Colseq) :
    ctreeProper (H (stepLen s et.length)) (cpcolor1 s g et) ∧
      ∀ x, ctreeMem (cpcolor1 s g et) x = true ↔
        ∃ et' ∈ cpcolor1Step s et, ctreeMem (g et') x = true := by
  have hgl : ∀ et', et' ∈ cpcolor1Step s et → ctreeProper (H (stepLen s et.length)) (g et') :=
    fun et' h => length_of_mem_cpcolor1Step h ▸ hg et'
  cases s with
  | r n =>
    refine ⟨hgl _ (by simp [cpcolor1Step]), fun x => ?_⟩
    simp [cpcolor1, cpcolor1Step]
  | r' =>
    simp only [cpcolor1]
    split
    · rename_i h
      refine ⟨trivial, fun x => ?_⟩
      simp [cpcolor1Step, h]
    · rename_i h
      refine ⟨hgl _ (by simp [cpcolor1Step, h]), fun x => ?_⟩
      simp [cpcolor1Step, h]
  | u =>
    have h₁ := hgl (c1 :: c1 :: et) (by simp [cpcolor1Step])
    have h₂ := hgl (c2 :: c2 :: et) (by simp [cpcolor1Step])
    have h₃ := hgl (c3 :: c3 :: et) (by simp [cpcolor1Step])
    refine ⟨ctree_union_proper h₁ (ctree_union_proper h₂ h₃), fun x => ?_⟩
    simp only [cpcolor1, ctree_mem_union h₁ (ctree_union_proper h₂ h₃), ctree_mem_union h₂ h₃]
    simp [cpcolor1Step]
  | k =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · simp only [cpcolor1]
      split
      · rename_i h
        exact ⟨trivial, fun x => by simp [cpcolor1Step, h]⟩
      · rename_i h
        refine ⟨hgl _ (by simp [cpcolor1Step, h]), fun x => ?_⟩
        simp [cpcolor1Step, h]
  | y =>
    rcases et with _ | ⟨e₁, et⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · have h₁ := hgl (e231 e₁ :: e312 e₁ :: et) (by simp [cpcolor1Step])
      have h₂ := hgl (e312 e₁ :: e231 e₁ :: et) (by simp [cpcolor1Step])
      refine ⟨ctree_union_proper h₁ h₂, fun x => ?_⟩
      simp only [cpcolor1, ctree_mem_union h₁ h₂]
      simp [cpcolor1Step]
  | h =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · simp only [cpcolor1]
      split
      · rename_i he
        have h₁ := hgl (e231 e₁ :: e231 e₁ :: et) (by simp [cpcolor1Step, he])
        have h₂ := hgl (e312 e₁ :: e312 e₁ :: et) (by simp [cpcolor1Step, he])
        refine ⟨ctree_union_proper h₁ h₂, fun x => ?_⟩
        simp only [ctree_mem_union h₁ h₂]
        simp [cpcolor1Step, he]
      · rename_i he
        refine ⟨hgl _ (by simp [cpcolor1Step, he]), fun x => ?_⟩
        simp [cpcolor1Step, he]
  | a =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · exact ⟨trivial, fun x => by simp [cpcolor1, cpcolor1Step]⟩
    · have hA : (if et = [] then e₁ :: e₂ :: et else et) =
          (if et = [] then [e₁, e₂] else et) := by split <;> simp_all
      simp only [cpcolor1, hA]
      split
      · rename_i he
        refine ⟨hgl _ (by simp [cpcolor1Step, he]), fun x => ?_⟩
        simp [cpcolor1Step, he]
      · rename_i he
        exact ⟨trivial, fun x => by simp [cpcolor1Step, he]⟩

/-! ### Programs -/

/-- **Forward trace sets**: the traces obtained from `et` by applying the steps of `cp` from left
to right with `cpcolor1Step`; `fwdTraces [] et = {et}` and
`fwdTraces (s :: cp) et = {T | ∃ et' ∈ cpcolor1Step s et, T ∈ fwdTraces cp et'}`. -/
def fwdTraces : Cprog → Colseq → Set Colseq
  | [], et => {et}
  | s :: cp, et => {T | ∃ et' ∈ cpcolor1Step s et, T ∈ fwdTraces cp et'}

/-- **Forward ring sizes**: `fwdLen [] L = L` and `fwdLen (s :: cp) L = fwdLen cp (stepLen s L)`. -/
def fwdLen : Cprog → ℕ → ℕ
  | [], L => L
  | s :: cp, L => fwdLen cp (stepLen s L)

/-- The tree computed by a sequence of steps from trees of uniform heights. -/
theorem foldr_cpcolor1_spec (cp : Cprog) {f : Colseq → Ctree} {H : ℕ → ℕ}
    (hf : ∀ et, ctreeProper (H et.length) (f et)) (et : Colseq) :
    ctreeProper (H (fwdLen cp et.length)) (cp.foldr cpcolor1 f et) ∧
      ∀ x, ctreeMem (cp.foldr cpcolor1 f et) x = true ↔
        ∃ T ∈ fwdTraces cp et, ctreeMem (f T) x = true := by
  induction cp generalizing et with
  | nil => exact ⟨hf et, fun x => by simp [fwdTraces]⟩
  | cons s cp ih =>
    obtain ⟨hp, hm⟩ := cpcolor1_spec s (H := fun L => H (fwdLen cp L)) (fun et => (ih et).1) et
    refine ⟨hp, fun x => ?_⟩
    rw [List.foldr_cons, hm]
    simp only [fwdTraces, Set.mem_ofPred_eq, (ih _).2]
    constructor
    · rintro ⟨et', h₁, T, h₂, h₃⟩; exact ⟨T, ⟨et', h₁, h₂⟩, h₃⟩
    · rintro ⟨T, ⟨et', h₁, h₂⟩, h₃⟩; exact ⟨et', h₁, T, h₂, h₃⟩

private theorem ctree_of_ttail_mem_c0 {y : Colseq} (h : c0 ∈ y) (x : Colseq) :
    ctreeMem (ctreeOfTtail y) x = false := by
  induction y generalizing x with
  | nil => simp at h
  | cons c y ih =>
    simp only [ctreeOfTtail, List.foldr_cons]
    rw [ctree_cons_e_spec, ctree_mem_cons]
    rcases x with _ | ⟨d, x⟩
    · simp [ctreeMem]
    · rw [ctree_mem_sel]
      by_cases hc : c = c0
      · subst hc; cases d <;> simp [ctreeSel, -c0_eq_zero]
      · have h' : c0 ∈ y := by
          simp only [List.mem_cons] at h
          exact h.resolve_left (Ne.symm hc)
        cases c <;> cases d <;> simp_all [ctreeSel, ctreeOfTtail, -c0_eq_zero]

theorem ctree_mem_of_ttail (y x : Colseq) :
    ctreeMem (ctreeOfTtail y) x = true ↔ c0 ∉ y ∧ x = y := by
  by_cases hc : c0 ∈ y
  · rw [ctree_of_ttail_mem_c0 hc]
    exact ⟨fun h => absurd h (by simp), fun h => absurd hc h.1⟩
  · rw [ctree_of_ttail_mem hc]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

private theorem length_ttail_tail (T : Colseq) (h : properTrace T.tail = true) :
    (ttail T.tail).length = T.length - 2 := by
  rcases T with _ | ⟨e₀, _ | ⟨e₁, T⟩⟩
  · simp [properTrace, headColor] at h
  · simp [properTrace, headColor] at h
  · simp only [List.tail_cons] at h ⊢
    simp [ttail, h, permt]

theorem cpbranch_proper (T : Colseq) : ctreeProper (T.length - 2) (cpbranch T) := by
  rw [cpbranch_spec]
  by_cases hp : properTrace T.tail = true
  · apply ctree_of_ttail_proper
    simp [etail, permt, length_ttail_tail T hp]
  · have : etail T.tail = [c0] := by
      simp only [Bool.not_eq_true] at hp
      simp [etail, ttail, hp, permt]
    rw [this]; trivial

theorem ctree_mem_cpbranch (T x : Colseq) :
    ctreeMem (cpbranch T) x = true ↔ c0 ∉ etail T.tail ∧ x = etail T.tail := by
  rw [cpbranch_spec, ctree_mem_of_ttail]

/-! ### Colour permutations -/

private theorem rot_permt (g : EdgePerm) (n : ℕ) (et : Colseq) :
    rot n (permt g et) = permt g (rot n et) := by
  simp [rot, permt, List.map_drop, List.map_take]

private theorem rotr_permt (g : EdgePerm) (n : ℕ) (et : Colseq) :
    rotr n (permt g et) = permt g (rotr n et) := by
  simp only [rotr, permt, List.length_map]; exact rot_permt g _ et

private theorem yh_perm (g : EdgePerm) (e : Color) :
    (e231 (g e) = g (e231 e) ∧ e312 (g e) = g (e312 e)) ∨
      (e231 (g e) = g (e312 e) ∧ e312 (g e) = g (e231 e)) := by
  revert g e; decide

private theorem mem_cpcolor1Step_permt (g : EdgePerm) (s : CpStep) (et x : Colseq) :
    x ∈ cpcolor1Step s (permt g et) ↔ ∃ y ∈ cpcolor1Step s et, x = permt g y := by
  cases s with
  | r n => simp [cpcolor1Step, rot_permt]
  | r' =>
    have hl : (permt g et).length = et.length := List.length_map _
    simp only [cpcolor1Step, hl, rotr_permt]
    split <;> simp
  | u => cases g <;> simp [cpcolor1Step, permt, permc] <;> tauto
  | k =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · simp [cpcolor1Step]
    · simp [cpcolor1Step]
    · simp only [permt_cons, cpcolor1Step, (permc_injective g).eq_iff]
      split <;> simp [permc_add]
  | y =>
    rcases et with _ | ⟨e₁, et⟩
    · simp [cpcolor1Step]
    · simp only [permt_cons, cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      rcases yh_perm g e₁ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp only [h₁, h₂]
      · simp only [h₁, h₂]; tauto
  | h =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · simp [cpcolor1Step]
    · simp [cpcolor1Step]
    · simp only [permt_cons, cpcolor1Step, (permc_injective g).eq_iff]
      split
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        rcases yh_perm g e₁ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp only [h₁, h₂, permt_cons]
        · simp only [h₁, h₂, permt_cons]; tauto
      · simp
  | a =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
    · simp [cpcolor1Step]
    · simp [cpcolor1Step]
    · simp only [permt_cons, cpcolor1Step, (permc_injective g).eq_iff]
      split
      · rcases et with _ | ⟨e₃, et⟩ <;> simp
      · simp

theorem mem_fwdTraces_permt (g : EdgePerm) (cp : Cprog) (et T : Colseq) :
    T ∈ fwdTraces cp (permt g et) ↔ ∃ T', T' ∈ fwdTraces cp et ∧ T = permt g T' := by
  induction cp generalizing et T with
  | nil => simp [fwdTraces]
  | cons s cp ih =>
    simp only [fwdTraces, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨et', h₁, h₂⟩
      obtain ⟨y, hy, rfl⟩ := (mem_cpcolor1Step_permt g s et et').1 h₁
      obtain ⟨T', hT', rfl⟩ := (ih y T).1 h₂
      exact ⟨T', ⟨y, hy, hT'⟩, rfl⟩
    · rintro ⟨T', ⟨y, hy, hT'⟩, rfl⟩
      exact ⟨permt g y, (mem_cpcolor1Step_permt g s et _).2 ⟨y, hy, rfl⟩,
        (ih y _).2 ⟨T', hT', rfl⟩⟩

private theorem ctree_mem_cpbranch_permt (g : EdgePerm) (T x : Colseq) :
    ctreeMem (cpbranch (permt g T)) x = ctreeMem (cpbranch T) x := by
  rw [cpbranch_spec, cpbranch_spec]
  have : (permt g T).tail = permt g T.tail := by cases T <;> rfl
  rw [this, etail_permt]

/-- Starting a forward computation anywhere in a colour-permutation class gives the same branch
traces. -/
private theorem exists_fwd_perm {cp : Cprog} {b₀ : Colseq} {S : Set Colseq}
    (hS : ∀ b ∈ S, ∃ g, b = permt g b₀) (h₀ : ∃ b ∈ S, ∃ g, b₀ = permt g b) (x : Colseq) :
    (∃ b ∈ S, ∃ T ∈ fwdTraces cp b, ctreeMem (cpbranch T) x = true) ↔
      ∃ T ∈ fwdTraces cp b₀, ctreeMem (cpbranch T) x = true := by
  constructor
  · rintro ⟨b, hb, T, hT, hm⟩
    obtain ⟨g, rfl⟩ := hS b hb
    obtain ⟨T', hT', rfl⟩ := (mem_fwdTraces_permt g cp b₀ T).1 hT
    exact ⟨T', hT', by rwa [ctree_mem_cpbranch_permt] at hm⟩
  · rintro ⟨T, hT, hm⟩
    obtain ⟨b, hb, g, rfl⟩ := h₀
    obtain ⟨T', hT', rfl⟩ := (mem_fwdTraces_permt g cp b T).1 hT
    exact ⟨b, hb, T', hT', by rwa [ctree_mem_cpbranch_permt] at hm⟩

/-! ### The symmetry reductions of `cpcolor0` -/

private theorem mem_baseTraces {b : Colseq} :
    b ∈ baseTraces ↔ b = [c1, c1] ∨ b = [c2, c2] ∨ b = [c3, c3] := by
  simp [baseTraces]

private theorem rot_cc (n : ℕ) (c : Color) : rot n [c, c] = [c, c] := by
  rcases n with _ | _ | n <;> simp [rot]

private theorem base_perm {b : Colseq} (hb : b ∈ baseTraces) : ∃ g, b = permt g [c1, c1] := by
  rcases mem_baseTraces.1 hb with rfl | rfl | rfl
  exacts [⟨e123, rfl⟩, ⟨e213, rfl⟩, ⟨e321, rfl⟩]

private theorem y_start (c : Color) (hc : c ≠ c0) :
    (∃ g : EdgePerm, [e231 c, e312 c, c] = permt g [c1, c2, c3]) ∧
      ∃ g : EdgePerm, [e312 c, e231 c, c] = permt g [c1, c2, c3] := by
  revert c; decide

private theorem u_start (c d : Color) (hc : c ≠ c0) (hd : d ≠ c0) :
    (∃ g : EdgePerm, [d, d, c, c] = permt g [c1, c1, c2, c2]) ∨
      ∃ g : EdgePerm, [d, d, c, c] = permt g [c1, c1, c1, c1] := by
  revert c d; decide

private theorem mem_fwd_of_perm {cp : Cprog} {g : EdgePerm} {b₀ T x : Colseq}
    (hT : T ∈ fwdTraces cp (permt g b₀)) (hm : ctreeMem (cpbranch T) x = true) :
    ∃ T' ∈ fwdTraces cp b₀, ctreeMem (cpbranch T') x = true := by
  obtain ⟨T', hT', rfl⟩ := (mem_fwdTraces_permt g cp b₀ T).1 hT
  exact ⟨T', hT', by rwa [ctree_mem_cpbranch_permt] at hm⟩

private theorem cpcolor0_spec_default (cp : Cprog)
    (h : cpcolor0 cp = cp.foldr cpcolor1 cpbranch [c1, c1]) :
    ctreeProper (fwdLen cp 2 - 2) (cpcolor0 cp) ∧
      ∀ x, ctreeMem (cpcolor0 cp) x = true ↔
        ∃ b ∈ baseTraces, ∃ T ∈ fwdTraces cp b, ctreeMem (cpbranch T) x = true := by
  obtain ⟨hp, hm⟩ := foldr_cpcolor1_spec cp (H := fun L => L - 2) cpbranch_proper [c1, c1]
  rw [h]
  refine ⟨hp, fun x => ?_⟩
  rw [hm, exists_fwd_perm (fun b hb => base_perm hb) ⟨[c1, c1], by simp [baseTraces], e123, rfl⟩]

/-- **The reduced colouring tree**: `cpcolor0 cp` is proper of height `fwdLen cp 2 - 2`, and holds
the branch traces of the forward traces of `cp` from the base traces. -/
theorem cpcolor0_spec : ∀ cp : Cprog,
    ctreeProper (fwdLen cp 2 - 2) (cpcolor0 cp) ∧
      ∀ x, ctreeMem (cpcolor0 cp) x = true ↔
        ∃ b ∈ baseTraces, ∃ T ∈ fwdTraces cp b, ctreeMem (cpbranch T) x = true
  | .r n :: cp => by
    obtain ⟨hp, hm⟩ := cpcolor0_spec cp
    refine ⟨hp, fun x => ?_⟩
    change ctreeMem (cpcolor0 cp) x = true ↔ _
    rw [hm]
    constructor
    · rintro ⟨b, hb, T, hT, h⟩
      refine ⟨b, hb, T, ⟨rot n b, by simp [cpcolor1Step], ?_⟩, h⟩
      rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;> rwa [rot_cc]
    · rintro ⟨b, hb, T, ⟨et', het', hT⟩, h⟩
      simp only [cpcolor1Step, List.mem_singleton] at het'
      subst het'
      refine ⟨b, hb, T, ?_, h⟩
      rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;> rwa [rot_cc] at hT
  | .y :: cp => by
    obtain ⟨hp, hm⟩ := foldr_cpcolor1_spec cp (H := fun L => L - 2) cpbranch_proper [c1, c2, c3]
    refine ⟨hp, fun x => ?_⟩
    change ctreeMem (cp.foldr cpcolor1 cpbranch [c1, c2, c3]) x = true ↔ _
    rw [hm, ← exists_fwd_perm (cp := cp) (b₀ := [c1, c2, c3])
      (S := {y | ∃ b ∈ baseTraces, y ∈ cpcolor1Step .y b})
      (fun y ⟨b, hb, hy⟩ => ?_) ⟨[c1, c2, c3], ⟨[c3, c3], by simp [baseTraces],
        by simp [cpcolor1Step, permc]⟩, e123, rfl⟩]
    · simp only [fwdTraces, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨b, hb, hy⟩, T, hT, h⟩; exact ⟨b, hb, T, ⟨y, hy, hT⟩, h⟩
      · rintro ⟨b, hb, T, ⟨y, hy, hT⟩, h⟩; exact ⟨y, ⟨b, hb, hy⟩, T, hT, h⟩
    · rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;>
        simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl
      exacts [(y_start c1 (by decide)).1, (y_start c1 (by decide)).2,
        (y_start c2 (by decide)).1, (y_start c2 (by decide)).2,
        (y_start c3 (by decide)).1, (y_start c3 (by decide)).2]
  | .u :: cp => by
    obtain ⟨hp₁, hm₁⟩ :=
      foldr_cpcolor1_spec cp (H := fun L => L - 2) cpbranch_proper [c1, c1, c2, c2]
    obtain ⟨hp₂, hm₂⟩ :=
      foldr_cpcolor1_spec cp (H := fun L => L - 2) cpbranch_proper [c1, c1, c1, c1]
    refine ⟨ctree_union_proper hp₁ hp₂, fun x => ?_⟩
    change ctreeMem (ctreeUnion (cp.foldr cpcolor1 cpbranch [c1, c1, c2, c2])
      (cp.foldr cpcolor1 cpbranch [c1, c1, c1, c1])) x = true ↔ _
    rw [ctree_mem_union hp₁ hp₂, Bool.or_eq_true, hm₁, hm₂]
    constructor
    · rintro (⟨T, hT, h⟩ | ⟨T, hT, h⟩)
      · exact ⟨[c2, c2], by simp [baseTraces], T, ⟨[c1, c1, c2, c2], by simp [cpcolor1Step], hT⟩,
          h⟩
      · exact ⟨[c1, c1], by simp [baseTraces], T, ⟨[c1, c1, c1, c1], by simp [cpcolor1Step], hT⟩,
          h⟩
    · rintro ⟨b, hb, T, ⟨y, hy, hT⟩, h⟩
      have key : ∀ c d : Color, c ≠ c0 → d ≠ c0 → T ∈ fwdTraces cp [d, d, c, c] →
          (∃ T ∈ fwdTraces cp [c1, c1, c2, c2], ctreeMem (cpbranch T) x = true) ∨
            ∃ T ∈ fwdTraces cp [c1, c1, c1, c1], ctreeMem (cpbranch T) x = true := by
        intro c d hc hd hT'
        rcases u_start c d hc hd with ⟨g, hg⟩ | ⟨g, hg⟩ <;> rw [hg] at hT'
        · exact Or.inl (mem_fwd_of_perm hT' h)
        · exact Or.inr (mem_fwd_of_perm hT' h)
      rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;>
        simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl | rfl <;> exact key _ _ (by decide) (by decide) hT
  | [] => cpcolor0_spec_default [] rfl
  | .r' :: cp => cpcolor0_spec_default _ rfl
  | .h :: cp => cpcolor0_spec_default _ rfl
  | .k :: cp => cpcolor0_spec_default _ rfl
  | .a :: cp => cpcolor0_spec_default _ rfl

/-! ### Program trace sets -/

private theorem mem_fwdTraces_append (l₁ l₂ : Cprog) (b T : Colseq) :
    T ∈ fwdTraces (l₁ ++ l₂) b ↔ ∃ m ∈ fwdTraces l₁ b, T ∈ fwdTraces l₂ m := by
  induction l₁ generalizing b with
  | nil => simp [fwdTraces]
  | cons s l₁ ih =>
    simp only [List.cons_append, fwdTraces, Set.mem_ofPred_eq, ih]
    constructor
    · rintro ⟨et', h₁, m, h₂, h₃⟩; exact ⟨m, ⟨et', h₁, h₂⟩, h₃⟩
    · rintro ⟨m, ⟨et', h₁, h₂⟩, h₃⟩; exact ⟨et', h₁, m, h₂, h₃⟩

/-- The program trace set is the forward trace set of the reversed program from the base
traces. -/
theorem mem_progTraces_iff (cp : Cprog) (T : Colseq) :
    T ∈ progTraces cp ↔ ∃ b ∈ baseTraces, T ∈ fwdTraces cp.reverse b := by
  induction cp generalizing T with
  | nil => simp [progTraces, fwdTraces]
  | cons s cp ih =>
    simp only [List.reverse_cons, mem_fwdTraces_append]
    change (∃ et ∈ progTraces cp, T ∈ cpcolor1Step s et) ↔ _
    simp only [ih, fwdTraces, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨et, ⟨b, hb, het⟩, hT⟩; exact ⟨b, hb, et, het, T, hT, rfl⟩
    · rintro ⟨b, hb, et, het, T', hT, rfl⟩; exact ⟨et, ⟨b, hb, het⟩, hT⟩

private theorem length_of_mem_fwdTraces {cp : Cprog} {et T : Colseq}
    (h : T ∈ fwdTraces cp et) : T.length = fwdLen cp et.length := by
  induction cp generalizing et with
  | nil => simp only [fwdTraces, Set.mem_singleton_iff] at h; subst h; rfl
  | cons s cp ih =>
    obtain ⟨et', h₁, h₂⟩ := h
    rw [ih h₂, length_of_mem_cpcolor1Step h₁]; rfl

private theorem fwdLen_reverse (cp : Cprog) : fwdLen cp.reverse 2 = cprsize cp := by
  have happ : ∀ (l₁ l₂ : Cprog) L, fwdLen (l₁ ++ l₂) L = fwdLen l₂ (fwdLen l₁ L) := by
    intro l₁ l₂; induction l₁ with
    | nil => intro L; rfl
    | cons s l₁ ih => intro L; exact ih _
  induction cp with
  | nil => rfl
  | cons s cp ih => rw [List.reverse_cons, happ, ih, cprsize_cons]; rfl

private theorem step_inv {s : CpStep} {et T : Colseq} (hs : sumt et = c0) (hc : c0 ∉ et)
    (hT : T ∈ cpcolor1Step s et) : sumt T = c0 ∧ c0 ∉ T := by
  have hrot : ∀ n (l : Colseq), (rot n l).Perm l := fun n l => by
    unfold rot
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hy : ∀ e : Color, e231 e + e312 e = e := by decide
  have hy0 : ∀ e : Color, e ≠ c0 → e231 e ≠ c0 ∧ e312 e ≠ c0 := by decide
  cases s with
  | r n =>
    simp only [cpcolor1Step, List.mem_singleton] at hT; subst hT
    exact ⟨by rw [sumt_eq_sum, (hrot n et).sum_eq, ← sumt_eq_sum, hs],
      fun h => hc ((hrot n et).mem_iff.1 h)⟩
  | r' =>
    simp only [cpcolor1Step] at hT
    split at hT
    · simp at hT
    · simp only [List.mem_singleton] at hT; subst hT
      exact ⟨by rw [rotr, sumt_eq_sum, (hrot _ et).sum_eq, ← sumt_eq_sum, hs],
        fun h => hc ((hrot _ et).mem_iff.1 h)⟩
  | u =>
    simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> exact ⟨by simp [hs], by simpa using hc⟩
  | k =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at hT
    split at hT
    · simp at hT
    · rename_i he
      simp only [List.mem_singleton] at hT; subst hT
      simp only [List.mem_cons, not_or] at hc
      refine ⟨by simpa [add_assoc] using hs, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => he ((add_eq_zero_iff_eq _ _).1 h.symm), hc.2.2⟩
  | y =>
    rcases et with _ | ⟨e₁, et⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at hT
    simp only [List.mem_cons, not_or] at hc
    have h0 := hy0 e₁ (Ne.symm hc.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · refine ⟨by rw [sumt_cons, sumt_cons, ← add_assoc, hy]; simpa using hs, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm h0.1, Ne.symm h0.2, hc.2⟩
    · refine ⟨by rw [sumt_cons, sumt_cons, ← add_assoc, add_comm (e312 e₁), hy]; simpa using hs, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm h0.2, Ne.symm h0.1, hc.2⟩
  | h =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at hT
    simp only [List.mem_cons, not_or] at hc
    split at hT
    · rename_i he
      subst he
      have h0 := hy0 e₁ (Ne.symm hc.1)
      have hs' : sumt et = c0 := by simpa using hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> refine ⟨by simp [hs'], ?_⟩ <;> simp only [List.mem_cons, not_or]
      · exact ⟨Ne.symm h0.1, Ne.symm h0.1, hc.2.2⟩
      · exact ⟨Ne.symm h0.2, Ne.symm h0.2, hc.2.2⟩
    · simp only [List.mem_singleton] at hT; subst hT
      refine ⟨by rw [sumt_cons, sumt_cons, add_left_comm]; simpa using hs, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hc.2.1, hc.1, hc.2.2⟩
  | a =>
    rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at hT
    simp only [List.mem_cons, not_or] at hc
    split at hT
    · rename_i he
      subst he
      simp only [List.mem_singleton] at hT; subst hT
      split
      · refine ⟨by simp, ?_⟩; simp only [List.mem_cons, not_or]; exact ⟨hc.1, hc.1, by simp⟩
      · exact ⟨by simpa using hs, hc.2.2⟩
    · simp at hT

/-- Every trace of a program trace set sums to `c0` and avoids `c0`. -/
theorem progTraces_inv (cp : Cprog) {T : Colseq} (hT : T ∈ progTraces cp) :
    sumt T = c0 ∧ c0 ∉ T := by
  induction cp generalizing T with
  | nil =>
    rcases mem_baseTraces.1 hT with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  | cons s cp ih =>
    obtain ⟨et, het, hT'⟩ := hT
    obtain ⟨h₁, h₂⟩ := ih het
    exact step_inv h₁ h₂ hT'

/-- Program trace sets are closed under colour permutations. -/
theorem permt_mem_progTraces (cp : Cprog) (g : EdgePerm) {T : Colseq} (hT : T ∈ progTraces cp) :
    permt g T ∈ progTraces cp := by
  rw [mem_progTraces_iff] at hT ⊢
  obtain ⟨b, hb, hT⟩ := hT
  refine ⟨permt g b, ?_, (mem_fwdTraces_permt g _ b _).2 ⟨T, hT, rfl⟩⟩
  rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;> cases g <;> simp [baseTraces, permt, permc]

/-! ### The colouring tree -/

private theorem ctree_eq_empty_of_proper_zero {t : Ctree} (ht : ctreeProper 0 t)
    (hm : ∀ x, ctreeMem t x = false) : t = .empty := by
  cases t with
  | node => simp [ctreeProper] at ht
  | leaf => simpa [ctreeMem] using hm []
  | empty => rfl

/-- **Properness of the colouring tree** (Gonthier's `cpcolor_proper`): `cpcolor cp` is a proper
tree of height `cprsize cp - 1`. -/
theorem cpcolor_proper (cp : Cprog) : ctreeProper (cprsize cp - 1) (cpcolor cp) := by
  obtain ⟨hp, hm⟩ := cpcolor0_spec cp.reverse
  rw [fwdLen_reverse] at hp
  unfold cpcolor
  by_cases h2 : 2 ≤ cprsize cp
  · rw [show cprsize cp - 1 = (cprsize cp - 2) + 1 by omega]
    exact ctree_cons_rot_proper hp
  · have hz : cpcolor0 cp.reverse = .empty := by
      apply ctree_eq_empty_of_proper_zero (by rwa [show cprsize cp - 2 = 0 by omega] at hp)
      intro x
      cases h : ctreeMem (cpcolor0 cp.reverse) x
      · rfl
      · obtain ⟨b, hb, T, hT, hmT⟩ := (hm x).1 h
        have hl := length_of_mem_fwdTraces hT
        rcases mem_baseTraces.1 hb with rfl | rfl | rfl <;>
        · change T.length = fwdLen cp.reverse 2 at hl
          rw [fwdLen_reverse] at hl
          rcases T with _ | ⟨e₀, _ | ⟨e₁, T⟩⟩
          · simp [cpbranch, ctreeMem] at hmT
          · simp [cpbranch, ctreeMem] at hmT
          · simp at hl; omega
    rw [hz]; trivial

/-- **Traces of the colouring tree, in terms of trace sets**: `cpcolor cp` contains `et` exactly
when some trace `T` of `progTraces cp` has `ttail et = etail T.tail` with `c0 ∉ etail T.tail`. -/
theorem ctree_mem_cpcolor_fwd (cp : Cprog) (et : Colseq) :
    ctreeMem (cpcolor cp) et = true ↔
      ∃ T ∈ progTraces cp, c0 ∉ etail T.tail ∧ ttail et = etail T.tail := by
  rw [cpcolor, ctree_mem_cons_rot, (cpcolor0_spec cp.reverse).2]
  simp only [mem_progTraces_iff, ctree_mem_cpbranch]
  constructor
  · rintro ⟨b, hb, T, hT, h⟩; exact ⟨T, ⟨b, hb, hT⟩, h⟩
  · rintro ⟨T, ⟨b, hb, hT⟩, h⟩; exact ⟨b, hb, T, hT, h⟩

private theorem etail_eq_ttail {et : Colseq} (h : evenTrace et = true) : etail et = ttail et := by
  simp [etail, etracePerm, h]

private theorem properTrace_of_c0 {l : Colseq} (h : c0 ∉ ttail l) : properTrace l = true := by
  by_contra hp
  simp only [Bool.not_eq_true] at hp
  exact h (by simp [ttail, hp])

/-- **Traces of the colouring tree** (Gonthier's `ctree_mem_cpcolor`, with the ring traces of the
configuration map replaced by the program trace set): `cpcolor cp` contains `et` exactly when `et`
is even and its completion `sumt et :: et` is in `progTraces cp`. -/
theorem ctree_mem_cpcolor_progTraces (cp : Cprog) (et : Colseq) :
    ctreeMem (cpcolor cp) et = true ↔ evenTrace et = true ∧ (sumt et :: et) ∈ progTraces cp := by
  rw [ctree_mem_cpcolor_fwd]
  constructor
  · rintro ⟨T, hT, hc0, he⟩
    have hpT : properTrace T.tail = true := by
      apply properTrace_of_c0
      intro h
      apply hc0
      rw [etail, mem_c0_permt]; exact h
    have hpe : properTrace et = true := by
      apply properTrace_of_c0
      rw [he]; intro h; apply hc0; exact h
    have hev : evenTrace et = true := by
      rw [evenTrace, he]; exact even_etail _
    refine ⟨hev, ?_⟩
    obtain ⟨g₁, hg₁⟩ := etail_perm et hpe
    obtain ⟨g₂, hg₂⟩ := etail_perm T.tail hpT
    rw [etail_eq_ttail hev, he, ← hg₂] at hg₁
    obtain ⟨h, hh⟩ := exists_permt_comp g₁.inv g₂ T.tail
    have het : et = permt h T.tail := by
      rw [hh, ← hg₁, permt_permt]
      conv_lhs => rw [← List.map_id et]
      exact (List.map_congr_left fun c _ => (inv_permc g₁ c).symm)
    rcases T with _ | ⟨t₀, T⟩
    · simp [properTrace, headColor] at hpT
    · have hs := (progTraces_inv cp hT).1
      simp only [List.tail_cons] at het
      have ht₀ : t₀ = sumt T := by
        rw [sumt_cons] at hs; exact (add_eq_zero_iff_eq _ _).1 hs
      have : sumt et :: et = permt h (t₀ :: T) := by
        rw [permt_cons, ht₀, het, sumt_permt]
      rw [this]; exact permt_mem_progTraces cp h hT
  · rintro ⟨hev, hT⟩
    refine ⟨_, hT, ?_, by simp [etail_eq_ttail hev]⟩
    have hc := (progTraces_inv cp hT).2
    simp only [List.tail_cons]
    rcases et with _ | ⟨e, et⟩
    · simp at hc
    · simp only [List.mem_cons, not_or] at hc
      have hp : properTrace (e :: et) = true := by
        simp only [properTrace, headColor, List.headD_cons, bne_iff_ne, ne_eq]
        exact Ne.symm hc.2.1
      rw [etail, mem_c0_permt]
      simp only [ttail, hp, ite_true, mem_c0_permt]
      exact hc.2.2

/-! ### Ring traces of configuration maps -/

/-- **The ring traces of a pointed map**: the traces `trace (map k (cpring pt))` of the map
colourings `k` (Gonthier's `ring_trace (cpring pt)`). -/
def ringTraceSet (p : PointedMap) : Set Colseq :=
  {et | Hypermap.RingTrace (p.map.cpring p.pt) et}

private theorem trace_cons_cons_self (a b : Color) (L : Colseq) :
    trace (a :: b :: a :: L) = (a + b) :: (b + a) :: trace (a :: L) := by
  rw [trace_cons, trace_cons]; rfl

theorem map_rot {α β : Type*} (f : α → β) (n : ℕ) (l : List α) :
    (rot n l).map f = rot n (l.map f) := by
  simp [rot, List.map_drop, List.map_take]

theorem trace_rot' (n : ℕ) (L : Colseq) : trace (rot n L) = rot n (trace L) := by
  by_cases h : n ≤ L.length
  · rw [rot_eq_rotate h, rot_eq_rotate (by simpa using h), trace_rot]
  · have h₁ : ∀ l : Colseq, l.length < n → rot n l = l := fun l hl => by
      simp [rot, List.drop_of_length_le hl.le, List.take_of_length_le hl.le]
    rw [h₁ L (by omega), h₁ _ (by simp; omega)]

namespace Hypermap

variable {G : Hypermap}

theorem coloring_node_ne {k : G.Dart → Color} (hk : Coloring k) (y : G.Dart) :
    k (G.node y) ≠ k y := by
  intro h
  have h₁ := hk.2 (G.edge (G.node y))
  rw [G.face_edge_node] at h₁
  exact hk.1 (G.node y) (h₁.symm.trans h.symm)

private theorem c0_not_mem_pairmap_of_chain {k : G.Dart → Color} (hk : Coloring k) :
    ∀ (x : G.Dart) (l : List G.Dart), List.IsChain (fun a b => G.node b = a) (x :: l) →
      c0 ∉ pairmap (· + ·) (k x) (l.map k)
  | _, [], _ => by simp [pairmap]
  | x, y :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [List.map_cons, pairmap, List.mem_cons, not_or]
    refine ⟨fun h0 => ?_, c0_not_mem_pairmap_of_chain hk y l h.2⟩
    have := (add_eq_zero_iff_eq _ _).1 h0.symm
    rw [← h.1] at this
    exact coloring_node_ne hk y this

variable (G) in
/-- Gonthier's `memc0_trace_cpring`: the ring trace of a colouring avoids `c0`. -/
theorem memc0_trace_cpring (x₀ : G.Dart) {k : G.Dart → Color} (hk : Coloring k) :
    c0 ∉ trace ((G.cpring x₀).map k) := by
  have hc := G.cycle_rev_cpring x₀
  rcases hr : G.cpring x₀ with _ | ⟨r₀, r⟩
  · simp [trace]
  · rw [hr] at hc
    obtain ⟨x, q, hxq⟩ : ∃ x q, (r₀ :: r).reverse = x :: q := by
      rcases h : (r₀ :: r).reverse with _ | ⟨x, q⟩
      · simp at h
      · exact ⟨x, q, rfl⟩
    rw [hxq, CyclePath] at hc
    have hch : List.IsChain (fun a b => G.node b = a) (x :: r₀ :: r) := by
      have := List.isChain_reverse.2 hc
      have e : (x :: q ++ [x]).reverse = x :: r₀ :: r := by
        rw [List.reverse_append, List.reverse_singleton, ← hxq, List.reverse_reverse]; rfl
      rw [e] at this
      exact this
    have hlast : x = (r₀ :: r).getLast (by simp) := by
      have := congrArg List.head? hxq
      rw [List.head?_reverse] at this
      simpa [List.getLast?_eq_some_getLast] using this.symm
    intro h0
    have h1 : c0 ∈ urtrace ((r₀ :: r).map k) := by
      rw [← urtrace_trace, urtrace_rot] at h0
      exact (List.mem_rotate).1 h0
    apply c0_not_mem_pairmap_of_chain hk x (r₀ :: r) hch
    rw [urtrace] at h1
    convert h1 using 2
    rw [hlast, List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast]; rfl

variable (G) (x₀ : G.Dart)

theorem length_cpring_pos : 0 < (G.cpring x₀).length := by
  rw [G.size_cpring]; exact G.minimalPeriod_node_pos x₀

/-- **Ring traces of a rotation step** (the ring-trace content of Gonthier's
`cpcolor1R_correct`). -/
theorem ringTraceSet_ecpR (n : ℕ) :
    ringTraceSet (G.ecpR x₀ n) = cpcolor1Set (.r n) (ringTraceSet ⟨G, x₀⟩) := by
  ext et
  simp only [ringTraceSet, cpcolor1Set, cpcolor1Step, List.mem_singleton, Set.mem_ofPred_eq,
    RingTrace]
  change (∃ k, Coloring k ∧ et = trace (((G.ecpR x₀ n).map.cpring (G.ecpR x₀ n).pt).map k)) ↔ _
  rw [G.cpring_ecpR]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨_, ⟨k, hk, rfl⟩, by rw [map_rot, trace_rot']⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, by rw [map_rot, trace_rot']⟩

/-- **Ring traces of a reverse rotation step** (Gonthier's `cpcolor1R'_correct`). -/
theorem ringTraceSet_ecpR' :
    ringTraceSet (G.ecpR' x₀) = cpcolor1Set .r' (ringTraceSet ⟨G, x₀⟩) := by
  have hR := G.ringTraceSet_ecpR x₀ (Function.minimalPeriod G.node x₀ - 1)
  change ringTraceSet (G.ecpR x₀ _) = _
  rw [hR]
  ext et
  simp only [cpcolor1Set, cpcolor1Step, Set.mem_ofPred_eq, ringTraceSet, RingTrace]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    simp only [List.mem_singleton] at het
    have hlen : 1 < (trace ((G.cpring x₀).map k)).length := by
      by_contra hl
      apply G.memc0_trace_cpring x₀ hk
      rcases h : G.cpring x₀ with _ | ⟨r₀, _ | ⟨r₁, r⟩⟩
      · have := G.length_cpring_pos x₀; simp [h] at this
      · simp [trace, ctrace, ptrace, pairmap, sumt]
      · simp [h] at hl
    split
    · omega
    · rw [het, rotr]; simp [G.size_cpring]
  · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    split at het
    · simp at het
    · simp only [List.mem_singleton] at het ⊢
      rw [het, rotr]
      simp [G.size_cpring]

/-- **Ring traces of the base map**: the traces `[c, c]`, `c ∈ {c1, c2, c3}`. -/
theorem ringTraceSet_cpmap0 : ringTraceSet ⟨cpmap0, true⟩ = baseTraces := by
  ext et
  simp only [ringTraceSet, RingTrace, Set.mem_ofPred_eq]
  change (∃ k, Coloring k ∧ et = trace ((cpmap0.cpring true).map k)) ↔ _
  rw [cpring0]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := hk.1 false
    change k true ≠ k false at h
    simp only [Bool.not_true, List.map_cons, List.map_nil, mem_baseTraces]
    revert h
    cases k false <;> cases k true <;> decide
  · intro h
    rcases (show et = [c1, c1] ∨ et = [c2, c2] ∨ et = [c3, c3] by simpa [baseTraces] using h)
      with rfl | rfl | rfl
    · refine ⟨fun b => if b then c1 else c0, ⟨?_, ?_⟩, rfl⟩ <;> intro b <;> cases b <;> decide
    · refine ⟨fun b => if b then c2 else c0, ⟨?_, ?_⟩, rfl⟩ <;> intro b <;> cases b <;> decide
    · refine ⟨fun b => if b then c3 else c0, ⟨?_, ?_⟩, rfl⟩ <;> intro b <;> cases b <;> decide

open EcpDart in
/-- **Ring traces of a `U` step** (the ring-trace content of Gonthier's `cpcolor1U_correct`). -/
theorem ringTraceSet_ecpU :
    ringTraceSet (G.ecpU x₀) = cpcolor1Set .u (ringTraceSet ⟨G, x₀⟩) := by
  ext et
  simp only [ringTraceSet, cpcolor1Set, cpcolor1Step, Set.mem_ofPred_eq, RingTrace]
  change (∃ k, @Coloring (G.ecpUMap x₀) k ∧ et = trace (((G.ecpU x₀).map.cpring
    (G.ecpU x₀).pt).map k)) ↔ _
  rw [G.cpring_ecpU]
  have hr := G.head_cpring x₀
  constructor
  · rintro ⟨k', hk', rfl⟩
    set k : G.Dart → Color := fun y => k' (icp y) with hkdef
    have hk : Coloring k := by
      refine ⟨fun y => hk'.1 (icp y), fun y => ?_⟩
      have h₁ := hk'.2 (icp y)
      change k' (G.ecpUFace x₀ (icp y)) = k' (icp y) at h₁
      simp only [ecpUFace] at h₁
      split at h₁
      · rename_i hy
        have h₂ := hk'.2 icpXe
        change k' (icp (G.node x₀)) = k' icpXe at h₂
        change k' (icp (G.face y)) = k' (icp y)
        rw [hy, h₂, h₁]
      · exact h₁
    have hXe : k' icpXe = k (G.node x₀) := (hk'.2 icpXe).symm
    have hne : k' icpXe + k' icpX ≠ c0 := fun h => hk'.1 icpX ((add_eq_zero_iff_eq _ _).1 h)
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    have hm : (G.cpring x₀).map k = k (G.node x₀) :: (G.cpring x₀).tail.map k := by
      conv_lhs => rw [hr]
      rfl
    have e : ((G.ecpU x₀).map.node (G.ecpU x₀).pt :: (G.ecpU x₀).pt ::
        (G.cpring x₀).map (G.icpU x₀)).map k' =
        k' icpXe :: k' icpX :: k (G.node x₀) :: ((G.cpring x₀).tail.map k) := by
      conv_lhs => rw [hr]
      simp only [List.map_cons, List.map_map]
      rfl
    rw [e, hXe, trace_cons_cons_self, ← hm, add_comm (k' icpX)]
    rw [hXe] at hne
    revert hne
    generalize k (G.node x₀) + k' icpX = c
    cases c <;> simp
  · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c : Color, c ≠ c0 ∧ et = c :: c :: trace ((G.cpring x₀).map k) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl
      exacts [⟨c1, by decide, rfl⟩, ⟨c2, by decide, rfl⟩, ⟨c3, by decide, rfl⟩]
    let k' : EcpDart G.Dart → Color
      | icpX => c + k (G.node x₀)
      | icpXe => k (G.node x₀)
      | icp y => k y
    refine ⟨k', ⟨?_, ?_⟩, ?_⟩
    · rintro (_ | _ | y)
      · change k (G.node x₀) ≠ c + k (G.node x₀)
        intro h; apply hc
        have := congrArg (· + k (G.node x₀)) h
        simpa [add_assoc] using this.symm
      · change c + k (G.node x₀) ≠ k (G.node x₀)
        intro h; apply hc
        have := congrArg (· + k (G.node x₀)) h
        simpa [add_assoc] using this
      · exact hk.1 y
    · rintro (_ | _ | y)
      · rfl
      · rfl
      · change k' (G.ecpUFace x₀ (icp y)) = k y
        simp only [ecpUFace]
        split
        · rename_i hy; change k (G.node x₀) = k y; rw [← hy]; exact hk.2 y
        · exact hk.2 y
    · have hm : (G.cpring x₀).map k = k (G.node x₀) :: (G.cpring x₀).tail.map k := by
        conv_lhs => rw [hr]
        rfl
      have e : ((G.ecpU x₀).map.node (G.ecpU x₀).pt :: (G.ecpU x₀).pt ::
          (G.cpring x₀).map (G.icpU x₀)).map k' =
          k (G.node x₀) :: (c + k (G.node x₀)) :: k (G.node x₀) :: ((G.cpring x₀).tail.map k) := by
        conv_lhs => rw [hr]
        simp only [List.map_cons, List.map_map]
        rfl
      have h₁ : ∀ a b : Color, a + (b + a) = b ∧ b + a + a = b := by decide
      rw [e, trace_cons_cons_self, ← hm, (h₁ _ _).1, (h₁ _ _).2]

/-- The ring is a node chain, cyclically: each dart is the node of the next one, and the last dart
is the node of the first. -/
theorem chain_cpring {r₀ : G.Dart} {r : List G.Dart} (hr : G.cpring x₀ = r₀ :: r) :
    List.IsChain (fun a b => G.node b = a) ((r₀ :: r).getLast (by simp) :: r₀ :: r) := by
  have hc := G.cycle_rev_cpring x₀
  rw [hr] at hc
  obtain ⟨x, q, hxq⟩ : ∃ x q, (r₀ :: r).reverse = x :: q := by
    rcases h : (r₀ :: r).reverse with _ | ⟨x, q⟩
    · simp at h
    · exact ⟨x, q, rfl⟩
  rw [hxq, CyclePath] at hc
  have hlast : x = (r₀ :: r).getLast (by simp) := by
    have := congrArg List.head? hxq
    rw [List.head?_reverse] at this
    simpa [List.getLast?_eq_some_getLast] using this.symm
  have := List.isChain_reverse.2 hc
  have e : (x :: q ++ [x]).reverse = x :: r₀ :: r := by
    rw [List.reverse_append, List.reverse_singleton, ← hxq, List.reverse_reverse]; rfl
  rw [e] at this
  rwa [← hlast]

/-- The dart after `face (edge x₀)` on a long ring: `face (edge (face (edge x₀)))` is the head of
`drop 3 (cpring x₀) ++ [node x₀]`. -/
theorem face_edge_third_cpring (hl : G.LongCpring x₀) :
    ∃ M', (G.cpring x₀).drop 3 ++ [G.node x₀] = G.face (G.edge (G.face (G.edge x₀))) :: M' := by
  have hr := G.head_long_cpring x₀ hl
  have key : ∀ d : G.Dart, G.node d = G.face (G.edge x₀) →
      d = G.face (G.edge (G.face (G.edge x₀))) := fun d hd =>
    G.node_injective (by rw [hd, G.node_face_edge])
  rcases hD : (G.cpring x₀).drop 3 with _ | ⟨d, D⟩
  · refine ⟨[], ?_⟩
    rw [hD] at hr
    have hch := G.chain_cpring x₀ hr
    simp only [List.getLast_cons_cons, List.getLast_singleton, List.isChain_cons_cons] at hch
    simp only [List.nil_append, List.cons.injEq, and_true]
    exact key _ hch.1
  · refine ⟨D ++ [G.node x₀], ?_⟩
    rw [hD] at hr
    have hch := G.chain_cpring x₀ hr
    simp only [List.isChain_cons_cons] at hch
    simp only [List.cons_append, List.cons.injEq, and_true]
    exact key _ hch.2.2.2.1

/-- The trace transformer of an `N` step: `e₁ :: e₂ :: e₃ :: et ↦ e₁ :: (e₂ + e₃) :: et` when
`e₂ ≠ e₃`, and nothing otherwise. -/
def cpcolorNStep : Colseq → List Colseq
  | e₁ :: e₂ :: e₃ :: et => if e₂ = e₃ then [] else [e₁ :: (e₂ + e₃) :: et]
  | _ => []

private theorem cpcolorNStep_trace (a b c m : Color) (M M' : Colseq) (h : M ++ [a] = m :: M') :
    cpcolorNStep (trace (a :: b :: c :: M)) = if b = m then [] else [trace (a :: b :: M)] := by
  rw [trace_cons, trace_cons]
  simp only [List.cons_append, h, pairmap, cpcolorNStep]
  have h₁ : ∀ b c m : Color, (b + c = c + m ↔ b = m) := by decide
  have h₂ : ∀ b c m : Color, b + c + (c + m) = b + m := by decide
  by_cases hb : b = m
  · simp [hb, add_comm]
  · simp only [show ¬ (b + c = c + m) from mt (h₁ b c m).1 hb, hb, ↓reduceIte, h₂]

open EcpDart in
/-- **Ring traces of an `N` step**: `cpcolorNStep` applied to the ring traces of the map. -/
theorem ringTraceSet_ecpN :
    ringTraceSet (G.ecpN x₀) = {et | ∃ et₀ ∈ ringTraceSet ⟨G, x₀⟩, et ∈ cpcolorNStep et₀} := by
  ext et
  simp only [ringTraceSet, Set.mem_ofPred_eq, RingTrace]
  change (∃ k, @Coloring (G.ecpNMap x₀) k ∧ et = trace (((G.ecpN x₀).map.cpring
    (G.ecpN x₀).pt).map k)) ↔ _
  rw [G.cpring_ecpN]
  by_cases hl : G.LongCpring x₀
  · simp only [hl, ↓reduceIte]
    have hr := G.head_long_cpring x₀ hl
    obtain ⟨M', hM'⟩ := G.face_edge_third_cpring x₀ hl
    set r₂ := G.face (G.edge x₀)
    set D := (G.cpring x₀).drop 3
    have hMk : ∀ k : G.Dart → Color, D.map k ++ [k (G.node x₀)] =
        k (G.face (G.edge r₂)) :: M'.map k := fun k => by
      rw [← List.map_singleton, ← List.map_append, hM', List.map_cons]
    have hmap : ∀ k : G.Dart → Color, (G.cpring x₀).map k =
        k (G.node x₀) :: k x₀ :: k r₂ :: D.map k := fun k => by
      conv_lhs => rw [hr]
      rfl
    constructor
    · rintro ⟨k', hk', rfl⟩
      set k : G.Dart → Color := fun y => k' (icp y) with hkdef
      have hX : k' icpX = k x₀ := (hk'.2 icpX).symm
      have hk : Coloring k := by
        refine ⟨fun y => hk'.1 (icp y), fun y => ?_⟩
        have h₁ := hk'.2 (icp y)
        change k' (G.ecpNFace x₀ (icp y)) = k' (icp y) at h₁
        simp only [ecpNFace] at h₁
        split at h₁
        · rename_i hy
          subst hy
          have h₂ := hk'.2 icpXe
          change k' (G.ecpNFace x₀ icpXe) = k' icpXe at h₂
          simp only [ecpNFace, hl, ↓reduceIte] at h₂
          change k' (icp (G.face _)) = k' (icp _)
          rw [h₂, h₁]
        · split at h₁
          · rename_i _ hy
            subst hy
            change k' (icp (G.face _)) = k' (icp _)
            rw [G.face_edge_node, ← h₁]
            exact hX.symm
          · exact h₁
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      have e : ((G.icpN x₀ (G.node x₀)) :: (G.ecpN x₀).pt :: D.map (G.icpN x₀)).map k' =
          k (G.node x₀) :: k x₀ :: D.map k := by
        simp only [List.map_cons, List.map_map, hX]
        rfl
      have hc0 := G.memc0_trace_cpring x₀ (k := k) hk
      have hc0' := (G.ecpN x₀).map.memc0_trace_cpring (G.ecpN x₀).pt hk'
      rw [G.cpring_ecpN] at hc0'
      simp only [hl, ↓reduceIte] at hc0'
      rw [e] at hc0'
      rw [e, hmap, cpcolorNStep_trace _ _ _ _ _ _ (hMk k)]
      split
      · rename_i hb
        exfalso; apply hc0'
        rw [trace_cons, List.cons_append, hMk k, pairmap, pairmap, hb]
        simp [add_self]
      · simp
    · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
      rw [hmap, cpcolorNStep_trace _ _ _ _ _ _ (hMk k)] at het
      split at het
      · simp at het
      · rename_i hb
        simp only [List.mem_singleton] at het
        subst het
        let k' : EcpDart G.Dart → Color
          | icpX => k x₀
          | icpXe => k (G.edge r₂)
          | icp y => k y
        have hXe : k (G.edge r₂) = k (G.face (G.edge r₂)) := (hk.2 _).symm
        refine ⟨k', ⟨?_, ?_⟩, ?_⟩
        · rintro (_ | _ | y)
          · change k (G.edge r₂) ≠ k x₀
            rw [hXe]; exact Ne.symm hb
          · change k x₀ ≠ k (G.edge r₂)
            rw [hXe]; exact hb
          · exact hk.1 y
        · rintro (_ | _ | y)
          · rfl
          · change k' (G.ecpNFace x₀ icpXe) = k (G.edge r₂)
            simp only [ecpNFace, hl, ↓reduceIte]
            exact hXe.symm
          · change k' (G.ecpNFace x₀ (icp y)) = k y
            simp only [ecpNFace]
            split
            · rename_i hy; rw [hy]
            · split
              · rename_i _ hy
                change k x₀ = k y
                rw [hy, ← hk.2 (G.edge (G.node x₀)), G.face_edge_node]
              · exact hk.2 y
        · simp only [List.map_cons, List.map_map]
          rfl
  · simp only [hl, ↓reduceIte]
    have hlen : ¬ 2 < (G.cpring x₀).length := fun h => hl ((G.size_long_cpring x₀).2 h)
    constructor
    · rintro ⟨k', hk', rfl⟩
      exfalso
      have hc0' := (G.ecpN x₀).map.memc0_trace_cpring (G.ecpN x₀).pt hk'
      rw [G.cpring_ecpN] at hc0'
      simp only [hl, ↓reduceIte] at hc0'
      apply hc0'
      simp [trace, ctrace, ptrace, pairmap, sumt]
    · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
      exfalso
      rcases h : G.cpring x₀ with _ | ⟨a, _ | ⟨b, _ | ⟨c, M⟩⟩⟩ <;> rw [h] at het hlen
      · simp [trace, cpcolorNStep] at het
      · simp [trace, ctrace, ptrace, pairmap, cpcolorNStep] at het
      · simp [trace, ctrace, ptrace, pairmap, cpcolorNStep] at het
      · simp at hlen

end Hypermap

/-! ### Composite steps -/

private theorem y_comp (t : Colseq) (h : c0 ∉ t) (et : Colseq) :
    (∃ t₁ ∈ cpcolor1Step .u t, et ∈ Hypermap.cpcolorNStep t₁) ↔ et ∈ cpcolor1Step .y t := by
  rcases t with _ | ⟨e₁, t⟩
  · simp [cpcolor1Step, Hypermap.cpcolorNStep]
  · simp only [List.mem_cons, not_or] at h
    cases e₁
    · exact absurd rfl h.1
    all_goals simp [cpcolor1Step, Hypermap.cpcolorNStep, permc]; tauto

private theorem h_comp (t : Colseq) (h : c0 ∉ t) (et : Colseq) :
    (∃ t₁ ∈ cpcolor1Step .y t, et ∈ Hypermap.cpcolorNStep t₁) ↔ et ∈ cpcolor1Step .h t := by
  rcases t with _ | ⟨e₁, _ | ⟨e₂, t⟩⟩
  · simp [cpcolor1Step, Hypermap.cpcolorNStep]
  · simp [cpcolor1Step, Hypermap.cpcolorNStep]
  · simp only [List.mem_cons, not_or] at h
    cases e₁
    · exact absurd rfl h.1
    all_goals cases e₂
    all_goals first | exact absurd rfl h.2.1 |
      simp [cpcolor1Step, Hypermap.cpcolorNStep, permc,
        show ∀ a b : Color, a + b = addc a b from fun _ _ => rfl, addc]

private theorem k_comp (t : Colseq) (hs : sumt t = c0) (et : Colseq) :
    (∃ t₁ ∈ cpcolor1Step .r' t, ∃ t₂ ∈ Hypermap.cpcolorNStep t₁, et ∈ cpcolor1Step (.r 1) t₂) ↔
      et ∈ cpcolor1Step .k t := by
  rcases t with _ | ⟨e₁, _ | ⟨e₂, t⟩⟩
  · simp [cpcolor1Step]
  · simp [cpcolor1Step]
  · rcases List.eq_nil_or_concat t with rfl | ⟨u, l, rfl⟩
    · have he : e₁ = e₂ := by
        simpa [sumt, add_eq_zero_iff_eq] using hs
      subst he
      simp [cpcolor1Step, Hypermap.cpcolorNStep, rotr, rot]
    · rw [List.concat_eq_append]
      have hr : rotr 1 (e₁ :: e₂ :: (u ++ [l])) = l :: e₁ :: e₂ :: u := by
        simp [rotr, rot]
      simp only [cpcolor1Step, List.length_cons]
      simp only [show ¬ (u ++ [l]).length + 1 + 1 ≤ 1 by omega, ↓reduceIte, List.mem_singleton,
        exists_eq_left, hr, Hypermap.cpcolorNStep]
      by_cases he : e₁ = e₂
      · simp [he]
      · simp [he, rot]

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

private theorem c0_not_mem_of_ringTraceSet {p : PointedMap} {t : Colseq}
    (h : t ∈ ringTraceSet p) : c0 ∉ t := by
  obtain ⟨k, hk, rfl⟩ := h
  exact p.map.memc0_trace_cpring p.pt hk

private theorem sumt_of_ringTraceSet {p : PointedMap} {t : Colseq}
    (h : t ∈ ringTraceSet p) : sumt t = c0 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact sumt_trace _

/-- **Ring traces of a `Y` step** (the `Y` case of Gonthier's `cpcolor1_correct`). -/
theorem ringTraceSet_ecpY :
    ringTraceSet (G.ecpY x₀) = cpcolor1Set .y (ringTraceSet ⟨G, x₀⟩) := by
  have hN := (G.ecpUMap x₀).ringTraceSet_ecpN EcpDart.icpX
  have hU := G.ringTraceSet_ecpU x₀
  change ringTraceSet ((G.ecpUMap x₀).ecpN EcpDart.icpX) = _
  rw [hN]
  change {et | ∃ et₀ ∈ ringTraceSet (G.ecpU x₀), et ∈ cpcolorNStep et₀} = _
  rw [hU]
  ext et
  simp only [cpcolor1Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t₁, ⟨t, ht, ht₁⟩, het⟩
    exact ⟨t, ht, (y_comp t (c0_not_mem_of_ringTraceSet ht) et).1 ⟨t₁, ht₁, het⟩⟩
  · rintro ⟨t, ht, het⟩
    obtain ⟨t₁, ht₁, het'⟩ := (y_comp t (c0_not_mem_of_ringTraceSet ht) et).2 het
    exact ⟨t₁, ⟨t, ht, ht₁⟩, het'⟩

/-- **Ring traces of an `H` step** (the `H` case of Gonthier's `cpcolor1_correct`). -/
theorem ringTraceSet_ecpH :
    ringTraceSet (G.ecpH x₀) = cpcolor1Set .h (ringTraceSet ⟨G, x₀⟩) := by
  have hN := (G.ecpY x₀).map.ringTraceSet_ecpN (G.ecpY x₀).pt
  change ringTraceSet ((G.ecpY x₀).map.ecpN (G.ecpY x₀).pt) = _
  rw [hN]
  change {et | ∃ et₀ ∈ ringTraceSet (G.ecpY x₀), et ∈ cpcolorNStep et₀} = _
  rw [G.ringTraceSet_ecpY x₀]
  ext et
  simp only [cpcolor1Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t₁, ⟨t, ht, ht₁⟩, het⟩
    exact ⟨t, ht, (h_comp t (c0_not_mem_of_ringTraceSet ht) et).1 ⟨t₁, ht₁, het⟩⟩
  · rintro ⟨t, ht, het⟩
    obtain ⟨t₁, ht₁, het'⟩ := (h_comp t (c0_not_mem_of_ringTraceSet ht) et).2 het
    exact ⟨t₁, ⟨t, ht, ht₁⟩, het'⟩

/-- **Ring traces of a `K` step** (Gonthier's `cpcolor1K_correct`). -/
theorem ringTraceSet_ecpK :
    ringTraceSet (G.ecpK x₀) = cpcolor1Set .k (ringTraceSet ⟨G, x₀⟩) := by
  set p := G.ecpR' x₀
  set q := p.map.ecpN p.pt
  change ringTraceSet (q.map.ecpR q.pt 1) = _
  rw [q.map.ringTraceSet_ecpR q.pt 1]
  change cpcolor1Set (.r 1) (ringTraceSet (p.map.ecpN p.pt)) = _
  rw [p.map.ringTraceSet_ecpN p.pt]
  change cpcolor1Set (.r 1) {et | ∃ et₀ ∈ ringTraceSet p, et ∈ cpcolorNStep et₀} = _
  rw [G.ringTraceSet_ecpR' x₀]
  ext et
  simp only [cpcolor1Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t₂, ⟨t₁, ⟨t, ht, ht₁⟩, ht₂⟩, het⟩
    exact ⟨t, ht, (k_comp t (sumt_of_ringTraceSet ht) et).1 ⟨t₁, ht₁, t₂, ht₂, het⟩⟩
  · rintro ⟨t, ht, het⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, het'⟩ := (k_comp t (sumt_of_ringTraceSet ht) et).2 het
    exact ⟨t₂, ⟨t₁, ⟨t, ht, ht₁⟩, ht₂⟩, het'⟩


theorem Coloring.ne_of_adj {H : Hypermap} {k : H.Dart → Color} (hk : Coloring k) {x y : H.Dart}
    (h : H.adj x y) : k x ≠ k y := by
  obtain ⟨z, hxz, hzy⟩ := h
  rw [hk.eq_of_cface hxz, ← hk.eq_of_cface hzy]
  exact (hk.1 z).symm

open Classical in
/-- **Ring traces of a merge step** (Gonthier's `cpcolor1A_correct`), given the ring of the merge
map (Gonthier's `cpring_ecpA`). -/
theorem ringTraceSet_ecpA_of_cpring
    (hring : (G.ecpA x₀).map.cpring (G.ecpA x₀).pt =
      if G.LongCpring x₀ then (G.cpring x₀).tail.tail else G.cpring x₀) :
    ringTraceSet (G.ecpA x₀) = cpcolor1Set .a (ringTraceSet ⟨G, x₀⟩) := by
  ext et
  simp only [ringTraceSet, cpcolor1Set, Set.mem_ofPred_eq, RingTrace]
  change (∃ k, @Coloring (G.ecpAMap x₀) k ∧ et = trace (((G.ecpA x₀).map.cpring
    (G.ecpA x₀).pt).map k)) ↔ _
  rw [hring]
  -- the trace computation, for a colouring giving `node x₀` and `face (edge x₀)` one colour
  have key : ∀ k : G.Dart → Color, Coloring k → k (G.node x₀) = k (G.face (G.edge x₀)) →
      trace ((if G.LongCpring x₀ then (G.cpring x₀).tail.tail else G.cpring x₀).map k) ∈
        cpcolor1Step .a (trace ((G.cpring x₀).map k)) := by
    intro k hk hm
    by_cases hl : G.LongCpring x₀
    · simp only [hl, ↓reduceIte]
      have hr := G.head_long_cpring x₀ hl
      rw [hr]
      simp only [List.tail_cons, List.map_cons]
      generalize hM : ((G.cpring x₀).drop 3).map k = M
      rw [trace_cons, trace_cons, hm]
      simp only [List.cons_append, pairmap, cpcolor1Step]
      simp only [add_comm (k x₀), ↓reduceIte]
      cases M <;> simp [pairmap]
    · simp only [hl, ↓reduceIte]
      have hlen : (G.cpring x₀).length ≤ 2 := by
        by_contra h; exact hl ((G.size_long_cpring x₀).2 (by omega))
      have h0 := G.memc0_trace_cpring x₀ hk
      rcases h : G.cpring x₀ with _ | ⟨a, _ | ⟨b, _ | ⟨c, M⟩⟩⟩
      · exact absurd h (G.cpring_ne_nil x₀)
      · rw [h] at h0; exact absurd (by simp [trace, ctrace, ptrace, sumt, pairmap]) h0
      · simp only [List.map_cons, List.map_nil, trace_cons, List.nil_append, List.cons_append,
          pairmap, cpcolor1Step, add_comm (k b), ↓reduceIte, List.mem_singleton]
      · rw [h] at hlen; simp at hlen
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkG : Coloring (G := G) k := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · exact (hk.ne_of_adj (G.sub_adj_icpA x₀ (G.adj_edge x))).symm
      · exact (hk.eq_of_cface (G.sub_cface_icpA x₀ (G.cface_face x))).symm
    exact ⟨_, ⟨k, hkG, rfl⟩, key k hkG (hk.eq_of_cface (G.cface_ecpA_merge x₀))⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, het⟩
    -- the merged faces have one colour
    have hm : k (G.node x₀) = k (G.face (G.edge x₀)) := by
      by_cases hl : G.LongCpring x₀
      · have hr := G.head_long_cpring x₀ hl
        rw [hr] at het
        simp only [List.map_cons, trace_cons, List.cons_append, pairmap, cpcolor1Step] at het
        split at het
        · rename_i he
          have := congrArg (· + k x₀) he
          simpa [add_comm, add_assoc] using this
        · simp at het
      · have : G.face (G.edge x₀) = G.node x₀ := by
          by_contra h; exact hl h
        rw [this]
    -- `k` is a colouring of the merge map
    have hb : ∀ z, G.fband [G.face (G.edge x₀), G.node x₀] z → k z = k (G.node x₀) := by
      rintro z ⟨w, hw, hzw⟩
      rw [hk.eq_of_cface hzw]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hm.symm
      · rfl
    have hk' : @Coloring (G.ecpAMap x₀) k := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · change k (G.ecpAEdge x₀ x) ≠ k x
        simp only [ecpAEdge]
        split
        · exact hk.1 x
        · rename_i hc
          simp only [not_not] at hc
          split
          · rename_i hx
            rw [hx, ← hk.2 (G.edge (G.node (G.node x₀))), G.face_edge_node]
            have e : k x₀ = k (G.edge (G.node x₀)) := by
              rw [← hk.2 (G.edge (G.node x₀)), G.face_edge_node]
            rw [e]; exact (hk.1 _).symm
          · split
            · rename_i _ hx
              have hc' : G.cface (G.edge x₀) (G.edge x) := by
                have : G.face (G.edge x) = G.node x₀ := by rw [hx, G.face_edge_node]
                exact cface_trans hc (by rw [← this]; exact cface_symm (G.cface_face _))
              rw [hk.eq_of_cface hc']
              exact hk.1 x
            · exact hk.1 x
      · have h₁ := (G.cface_icpA x₀ x ((G.ecpAMap x₀).face x)).1
          ((G.ecpAMap x₀).cface_face x)
        rcases h₁ with h₁ | ⟨hx, hfx⟩
        · exact (hk.eq_of_cface h₁).symm
        · rw [hb _ hx, hb _ hfx]
    refine ⟨k, hk', ?_⟩
    have hk2 := key k hk hm
    -- both `et` and the merge-map trace are the unique output of the `a` step
    have huniq : ∀ t a b : Colseq, a ∈ cpcolor1Step .a t → b ∈ cpcolor1Step .a t → a = b := by
      intro t a b ha hb'
      rcases t with _ | ⟨e₁, _ | ⟨e₂, t⟩⟩ <;> simp only [cpcolor1Step, List.not_mem_nil] at ha
      split at ha <;> simp only [cpcolor1Step, List.mem_singleton] at ha hb' <;> simp_all
    exact huniq _ _ _ het hk2


/-- **Ring traces of a merge step** (Gonthier's `cpcolor1A_correct`). -/
theorem ringTraceSet_ecpA :
    ringTraceSet (G.ecpA x₀) = cpcolor1Set .a (ringTraceSet ⟨G, x₀⟩) :=
  G.ringTraceSet_ecpA_of_cpring x₀ (G.cpring_ecpA x₀)

end Hypermap

/-! ### Ring traces of construction programs -/

/-- **Ring traces of a program map** (the `cp_extcol` induction of Gonthier's
`cpcolor1_correct`): the ring traces of `cpmap cp` are `progTraces cp`. -/
theorem ringTraceSet_cpmap : ∀ cp : Cprog, ringTraceSet (cpmap cp) = progTraces cp
  | [] => Hypermap.ringTraceSet_cpmap0
  | s :: cp => by
    have ih := ringTraceSet_cpmap cp
    change _ = cpcolor1Set s (progTraces cp)
    rw [← ih]
    cases s with
    | r n => exact (cpmap cp).map.ringTraceSet_ecpR (cpmap cp).pt n
    | r' => exact (cpmap cp).map.ringTraceSet_ecpR' (cpmap cp).pt
    | y => exact (cpmap cp).map.ringTraceSet_ecpY (cpmap cp).pt
    | h => exact (cpmap cp).map.ringTraceSet_ecpH (cpmap cp).pt
    | u => exact (cpmap cp).map.ringTraceSet_ecpU (cpmap cp).pt
    | k => exact (cpmap cp).map.ringTraceSet_ecpK (cpmap cp).pt
    | a => exact (cpmap cp).map.ringTraceSet_ecpA (cpmap cp).pt

/-- **Traces of the colouring tree** (Gonthier's `ctree_mem_cpcolor`): `cpcolor cp` contains `et`
exactly when `et` is even and `sumt et :: et` is a ring trace of `cpmap cp`. -/
theorem ctree_mem_cpcolor (cp : Cprog) (et : Colseq) :
    ctreeMem (cpcolor cp) et = true ↔ evenTrace et = true ∧
      Hypermap.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) (sumt et :: et) := by
  rw [ctree_mem_cpcolor_progTraces, ← ringTraceSet_cpmap cp]
  rfl

/-- Cubic programs have no merge steps. -/
theorem ne_a_of_cubicProg {cp : Cprog} (hcp : cubicProg cp = true) : ∀ s ∈ cp, s ≠ .a := by
  induction cp with
  | nil => simp
  | cons s cp ih =>
    intro s' hs'
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    all_goals
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact fun h => nomatch h
      · exact ih hcp s' hs'

/-- **Ring traces of cubic program maps**: `ringTraceSet (cpmap cp) = progTraces cp`. -/
theorem ringTraceSet_cpmap_of_cubic {cp : Cprog} (_hcp : cubicProg cp = true) :
    ringTraceSet (cpmap cp) = progTraces cp :=
  ringTraceSet_cpmap cp

/-- **Soundness of configuration trace sets**: every trace of `progTraces cf.prog` is a ring
trace of the configuration map. -/
theorem ringTrace_cfmap_of_mem_progTraces (cf : Config) {et : Colseq}
    (het : et ∈ progTraces cf.prog) :
    Hypermap.RingTrace ((cfmap cf).map.cpring (cfmap cf).pt) et := by
  rw [← ringTraceSet_cpmap] at het
  exact het

/-- **Completeness of the colouring tree** (the `←` half of Gonthier's `ctree_mem_cpcolor` for
cubic programs): an even partial trace whose completion is a ring trace of `cpmap cp` is in
`cpcolor cp`. -/
theorem ctree_mem_cpcolor_of_ringTrace {cp : Cprog} (_hcp : cubicProg cp = true) {et : Colseq}
    (he : evenTrace et = true)
    (hr : Hypermap.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) (sumt et :: et)) :
    ctreeMem (cpcolor cp) et = true :=
  (ctree_mem_cpcolor cp et).2 ⟨he, hr⟩

end MetaMathlibExt.FourColor
