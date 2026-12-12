/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Orientation of cycle traffic from lap products

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected graph walks, pp. 35–37. Vadhan describes finite walk transitions.
The orientation inverse problem and monotonicity of the winding readout are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorientedCycleTrafficWinding
open Finset
variable {I : Type*} [Fintype I]

/-- **Signed winding product.** Multiply the clockwise flows around one complete
cycle and subtract the corresponding product for a counterclockwise lap. This uses
traffic, not row-normalized transition probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected graph walks, pp. 35–37. Vadhan studies directed and undirected
walks. This statistic compares two complete orientations of a cycle. -/
noncomputable def winding (f b : I → ℝ) := (∏ i,f i)-∏ i,b i

/-- **Orientation from edge totals and one lap statistic.** On a finite nonempty
cycle, suppose the sum of the clockwise and counterclockwise traffic on each edge is
known. The nonnegative balanced flows are exactly half the edge total plus or minus
one common half-current. Its feasible interval is specified by the edgewise bounds.
The winding product is strictly increasing on this interval, so the edge totals and one
winding observation determine every directed flow, even when some flows can vanish.
The algebraic balance is for directed edge slots; no walk normalization is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected graph walks, pp. 35–37. Vadhan describes transition flow on
finite graphs. The cycle traffic parameterization and orientation identification are proved here.
-/
theorem identify (σ : Equiv.Perm I) (o : I) (reach : ∀ i, ∃ n, (σ^[n]) o = i) (w : I → ℝ) :
    let fw := fun (t : ℝ) i ↦ (w i+t)/2; let bw := fun (t : ℝ) i ↦ (w i-t)/2
    let ok := fun t ↦ ∀ i,|t|≤w i
    let fit := fun (f b : I → ℝ) ↦ ∀ i,0≤f i ∧ 0≤b i ∧ f i+b i=w i ∧
      f i+b (σ i)=b i+f (σ i)
    (∀ f b,fit f b ↔ ∃ t,ok t ∧ f=fw t ∧ b=bw t) ∧
      (∀ s t,ok s → ok t → s<t → winding (fw s) (bw s)<winding (fw t) (bw t)) ∧
      ∀ f b f' b',fit f b → fit f' b' → winding f b=winding f' b' → f=f' ∧ b=b' := by
  intro fw bw ok fit
  have param (f b : I → ℝ) : fit f b ↔ ∃ t,ok t ∧ f=fw t ∧ b=bw t := by
    constructor
    · intro h; let t := f o-b o
      have cur i : f i-b i=t := by
        obtain ⟨n,rfl⟩ := reach i
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply']; linarith [(h ((σ^[n]) o)).2.2.2]
      refine ⟨t,fun i ↦ abs_le.mpr ⟨?_,?_⟩,funext fun i ↦ ?_,funext fun i ↦ ?_⟩
      all_goals have row := h i; have eq := cur i; try dsimp only [fw,bw]
      all_goals grind
    · rintro ⟨t,ot,rfl,rfl⟩ i; have cap := abs_le.mp (ot i)
      dsimp only [fw,bw]; refine ⟨by linarith,by linarith,by ring,by ring⟩
  have strict s t (os : ok s) (ot : ok t) (st : s<t) :
      winding (fw s) (bw s)<winding (fw t) (bw t) := by
    have fpos i : 0≤fw s i := by dsimp [fw]; linarith [(abs_le.mp (os i)).1]
    have bpos i : 0≤bw t i := by dsimp [bw]; linarith [(abs_le.mp (ot i)).2]
    have fl i : fw s i<fw t i := by dsimp [fw]; linarith
    have bl i : bw t i<bw s i := by dsimp [bw]; linarith
    have prod {u v : I → ℝ} (nn : ∀ i,0≤u i) (inc : ∀ i,u i<v i) : (∏ i,u i)<∏ i,v i := by
      classical
      rw [← prod_erase_mul univ u (mem_univ o),← prod_erase_mul univ v (mem_univ o)]
      have weak := prod_le_prod₀ (s := univ.erase o) (fun i _ ↦ nn i) (fun i _ ↦ (inc i).le)
      have pos := prod_pos (s := univ.erase o) (fun i _ ↦ (nn i).trans_lt (inc i))
      exact (mul_le_mul_of_nonneg_right weak (nn o)).trans_lt (mul_lt_mul_of_pos_left (inc o) pos)
    dsimp [winding]; linarith [prod fpos fl,prod bpos bl]
  refine ⟨param,strict,?_⟩; intro f b f' b' h h' eq
  obtain ⟨s,os,rfl,rfl⟩ := (param _ _).mp h; obtain ⟨t,ot,rfl,rfl⟩ := (param _ _).mp h'
  rcases lt_trichotomy s t with l|l|l
  · exact False.elim ((strict s t os ot l).ne eq)
  · subst t; exact ⟨rfl,rfl⟩
  · exact False.elim ((strict t s ot os l).ne eq.symm)

end MathlibExt.Probability.UnorientedCycleTrafficWinding
