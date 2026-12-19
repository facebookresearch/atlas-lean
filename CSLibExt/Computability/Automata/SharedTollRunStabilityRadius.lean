/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Fixed-run optimality under shared toll perturbations -/

@[expose] public section
namespace RunRadius
open Finset

/-- **The perturbed run cost uses the same toll change at every occurrence of a label.**
The feature coordinates may be signed; ordinary transition counts are a special case.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
state transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
state transitions on words. Defined here. -/
def cost {R J : Type*} [Fintype J] (base : R → Rat) (use : R → J → Rat) (z : J → Rat) (r : R) :=
  base r+∑ j,use r j*z j

/-- **Exposure measures the weighted difference between the two run-count vectors.**
A coordinate used equally by both runs does not affect their cost gap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
state transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
run transitions. Defined here. -/
def exposure {R J : Type*} [Fintype J] (use : R → J → Rat) (scale : J → Rat) (r s : R) :=
  ∑ j,scale j*|use r j-use s j|

/-- **The largest safe radius is the least gap-to-exposure ratio if a positive exposure exists.**
A finite family of candidate runs is specified by its nominal rational costs
and shared feature vectors, with a nominal minimizer selected. Each coordinate may
move in either direction by its nonnegative scale times the radius. The run stays a
minimizer throughout the closed box exactly up to the stated radius, inclusive. If
no rival has positive exposure then every radius is safe. Against each fixed rival
the worst gap is attained by an allowed perturbation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
state transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word runs. The shared-toll model is local. Proved here. -/
theorem radius {R J : Type*} [Fintype J] (runs : Finset R) (c : R) (base : R → Rat)
     (use : R → J → Rat) (scale : J → Rat) (nn : ∀ j, 0 ≤ scale j)
    (best : ∀ r ∈ runs, base c ≤ base r) :
    let box := fun (t : Rat) (z : J → Rat) => ∀ j,|z j|≤t*scale j
    let safe := fun t => ∀ z,box t z → ∀ r ∈ runs,cost base use z c≤cost base use z r
    let D := fun r => exposure use scale c r
    (∀ r ∈ runs,∀ t≥0,IsGreatest {v | ∃ z,box t z ∧ v=cost base use z c-cost base use z r}
      (base c-base r+t*D r)) ∧ (∀ t≥0,safe t ↔ ∀ r ∈ runs,t*D r≤base r-base c) ∧
    ((∀ r ∈ runs,D r=0) ∧ (∀ t≥0,safe t) ∨ ∃ r ∈ runs,0<D r ∧
      ∀ t≥0,safe t ↔ t≤(base r-base c)/D r) := by
  classical
  intro box safe D
  have gap (r z) : cost base use z c-cost base use z r=base c-base r+
      ∑ j,(use c j-use r j)*z j := by simp [cost,sub_mul,sum_sub_distrib]; ring
  have mx (r : R) (t : Rat) (nt : 0≤t) : IsGreatest
      {v | ∃ z,box t z ∧ v=cost base use z c-cost base use z r} (base c-base r+t*D r) := by
    let a (j) := use c j-use r j
    have expand : t*D r=∑ j,|a j| * (t*scale j) := by
      simp only [D,exposure,mul_sum]; apply sum_congr rfl; intro j _; dsimp [a]; ring
    let z (j) := if a j<0 then -(t*scale j) else t*scale j
    have nz (j) : 0≤t*scale j := mul_nonneg nt (nn j)
    constructor
    · refine ⟨z,fun j => ?_,?_⟩
      · dsimp [z]; split_ifs <;> simp [abs_of_nonneg (nz j)]
      · rw [gap,expand]; congr 1; apply sum_congr rfl; intro j _; change |a j| * _=a j*z j
        by_cases e : a j<0 <;> simp [z,e,abs_of_neg,abs_of_nonneg,le_of_not_gt]
    · rintro _ ⟨x,h,rfl⟩; rw [gap,expand]; apply add_le_add_right; apply sum_le_sum; intro j _
      exact (le_abs_self _).trans (by rw [abs_mul]
                                      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
  have crit (t : Rat) (le : 0≤t) : safe t ↔ ∀ r ∈ runs,t*D r≤base r-base c := by
    constructor
    · intro h r rm; obtain ⟨z,hz,eq⟩ := (mx r t le).1; have := h z hz r rm; linarith
    · intro g z hz r rm; have b := (mx r t le).2 ⟨z,hz,rfl⟩; have := g r rm; linarith
  refine ⟨fun r _ t h => mx r t h,crit,?_⟩
  have pos (r) : 0≤D r := sum_nonneg (fun j _ => mul_nonneg (nn j) (abs_nonneg _))
  let S := runs.filter (fun r => 0<D r)
  by_cases ne : S.Nonempty
  · obtain ⟨r,rm,low⟩ := exists_min_image S (fun s => (base s-base c)/D s) ne
    obtain ⟨rmem,rp⟩ := mem_filter.mp rm; right; refine ⟨r,rmem,rp,?_⟩; intro t nt; rw [crit t nt]
    constructor
    · intro g; exact (le_div_iff₀ rp).2 (g r rmem)
    · intro bound s sm; by_cases sp : 0<D s
      · exact (le_div_iff₀ sp).1 (bound.trans (low s (mem_filter.mpr ⟨sm,sp⟩)))
      · have eq : D s=0 := le_antisymm (le_of_not_gt sp) (pos _); have b := best s sm
        rw [eq]; linarith
  · left; have zero (r) (rm : r ∈ runs) : D r=0 := by
            have no : ¬0<D r := fun e => ne ⟨r,mem_filter.mpr ⟨rm,e⟩⟩; linarith [pos r]
    exact ⟨zero,fun t nt => (crit t nt).2 (fun r rm => by
      rw [zero r rm]; have := best r rm; linarith)⟩

/-- **A run log records a toll label for every transition taken on a word.**
Different state/letter pairs may share one label. Each traversal still contributes
one occurrence to the log, including repeated traversals.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
state transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic labelled transitions. Defined here. -/
def log {Q A J : Type*} (M : DFA A Q) (tag : Q → A → J) (q : Q) : List A → List J
  | [] => [] | a::w => tag q a::log M tag (M.step q a) w

/-- **Shared toll robustness on actual word runs depends on label multiplicity differences.**
Fix an initial state and a finite menu of words with nominal rational costs. The
selected word is nominally no dearer than any menu entry. Each visited label adds its
own perturbation on every visit. Robust optimality at a nonnegative radius is exactly
the family of rival-gap tests below, irrespective of repeated visits or shared labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
state transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs. Proved here. -/
theorem wordRuns {Q A J : Type*} [Fintype J] [DecidableEq J] (M : DFA A Q) (tag : Q → A → J)
    (q : Q) (S : Finset (List A)) (c : List A) (base : List A → Rat) (a : J → Rat)
    (weights : ∀ j, 0 ≤ a j) (best : ∀ w ∈ S, base c ≤ base w) (t : Rat) (pos : 0 ≤ t) :
    let use := fun w j => ((log M tag q w).count j : Rat)
    let actual := fun (z : J → Rat) w => base w+((log M tag q w).map z).sum
    (∀ z : J → Rat,(∀ j,|z j|≤t*a j) → ∀ w ∈ S,actual z c≤actual z w) ↔
      ∀ w ∈ S,t*exposure use a c w≤base w-base c := by
  classical
  intro use actual
  have tally (z : J → Rat) (v : List J) : (v.map z).sum=∑ j,(v.count j:Rat)*z j := by
    induction v with
    | nil => simp
    | cons h v ih =>
      have step (j) : ((h::v).count j:Rat)*z j=(v.count j:Rat)*z j+
          (if h=j then z j else 0) := by
        by_cases e : h=j
        · subst j; simp [add_mul]
        · simp [List.count_cons_of_ne e,e]
      simp only [List.map_cons,List.sum_cons,step,sum_add_distrib,ih]; simp [add_comm]
  have eq (z) (w) : actual z w=cost base use z w := by dsimp [actual,cost,use]; rw [tally]
  simpa only [eq] using (radius S c base use a weights best).2.1 t pos

end RunRadius
