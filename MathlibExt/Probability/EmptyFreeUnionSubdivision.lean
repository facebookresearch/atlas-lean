/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# The deterministic entrance mask for fine union subdivisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares event probabilities for finite laws. The
interpolation and deterministic support core for empty-free union roots are local.
-/

@[expose] public section

namespace MathlibExt.Probability.EmptyFreeUnionSubdivision
open Finset Real Filter Topology

/-- **Containment readings of one probability law on subsets of a finite roster.**
For each inspection set, report the probability that every marked label lies inside it.
The atom probabilities are nonnegative and sum to one. Zeros are allowed both among
these atoms and in the readings; independent unions multiply containment readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite laws by event probabilities. This specific
family of set readings is defined here. -/
def feasible {I : Type*} [Fintype I] (h : Finset I → ℝ) : Prop :=
  ∃ p : Finset I → ℝ,(∀ S,0≤p S) ∧ (∑ S,p S)=1 ∧ ∀ A,(∑ S∈A.powerset,p S)=h A

private theorem closedLaw {I : Type*} [Fintype I] : IsClosed {h : Finset I → ℝ | feasible h} := by
  classical
  let box : Set (Finset I → ℝ) := Set.Icc 0 1
  let P := box ∩ {p : Finset I → ℝ | (∑ S,p S)=1}
  let Z := fun (p : Finset I → ℝ) (A : Finset I) ↦ ∑ S∈A.powerset,p S
  have cc : Continuous Z := by apply continuous_pi; intro A; fun_prop
  have cP : IsCompact P := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have eq : {h : Finset I → ℝ | feasible h}=Z '' P := by
    ext h; constructor
    · rintro ⟨p,np,sum,eq⟩
      have bound S : p S≤1 := sum ▸ single_le_sum (fun S _ ↦ np S) (mem_univ S)
      exact ⟨p,⟨⟨np,bound⟩,sum⟩,funext eq⟩
    · rintro ⟨p,⟨bd,sum⟩,rfl⟩; exact ⟨p,bd.1,sum,fun _ ↦ rfl⟩
  rw [eq]; exact (cP.image cc).isClosed

private theorem product {I : Type*} [Fintype I] {u v : Finset I → ℝ}
    (hu : feasible u) (hv : feasible v) : feasible (fun A ↦ u A*v A) := by
  classical
  obtain ⟨p,np,sp,pu⟩ := hu; obtain ⟨q,nq,sq,qv⟩ := hv
  let k := fun (A : Finset I) ↦ ∑ x : Finset I,∑ y : Finset I,if x∪y=A then p x*q y else 0
  have obs (A : Finset I) : (∑ B∈A.powerset,k B)=u A*v A := by
    dsimp only [k]; rw [sum_comm]; simp_rw [sum_comm (s := A.powerset) (t := univ)]
    simp only [sum_ite_eq,mem_powerset,union_subset_iff]; rw [←pu,←qv,sum_mul]
    have restr (g : Finset I → ℝ) : (∑ x∈A.powerset,g x)=∑ x,if x⊆A then g x else 0 := by
      rw [←sum_filter]; congr 1; ext x; simp
    simp_rw [mul_sum]; rw [restr]; apply sum_congr rfl
    intro x _; by_cases h : x⊆A
    · simp only [h,true_and,ite_true]; exact (restr _).symm
    · simp [h]
  have nn (A : Finset I) : 0 ≤ k A := by
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split_ifs <;> first | exact mul_nonneg (np x) (nq y) | exact le_rfl
  refine ⟨k, nn, ?_, obs⟩
  have total (p : Finset I → ℝ) : (∑ S∈(univ : Finset I).powerset,p S)=∑ S,p S := by simp
  simpa [total,←pu,←qv,sp,sq] using obs univ

private theorem natPowers {I : Type*} [Fintype I] (h : Finset I → ℝ) (hh : feasible h) :
    ∀ n : ℕ,feasible (fun A ↦ h A^n) := by
  classical
  intro n; induction n with
  | zero =>
    refine ⟨fun S ↦ if S=∅ then 1 else 0,fun S ↦ by dsimp; split_ifs <;> norm_num,by simp,?_⟩
    intro A; simp
  | succ n ih => simpa [pow_succ] using product ih hh

/-- **Fine union roots force a nonempty common core and subdivisions at all real times.**
Let nonnegative containment readings on a finite set assign zero to the empty inspection.
For arbitrarily large positive integers, raising each reading to the reciprocal of that
integer gives another probability containment table, with zeros still zero.
Then every positive real power is
a containment table. Moreover there is a nonempty set of labels such that a reading is
positive exactly when the inspection includes that entire set. The limiting table as
the exponent decreases to zero therefore comes from a deterministic nonempty mask,
not from a choice between several minimal masks. The root orders need not be nested.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan describes finite distributions through event tests. The
interpolation from unbounded orders and the deterministic entrance mask for zero empty mass are
proved here. -/
theorem interpolate {I : Type*} [Fintype I] (h : Finset I → ℝ) (hn : ∀ A, 0 ≤ h A)
    (empty : h ∅ = 0) (roots : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ feasible (fun A ↦ (h A) ^ (1 / (m : ℝ)))) :
    (∀ t : ℝ,0<t → feasible (fun A ↦ (h A)^t)) ∧
      ∃ C : Finset I,C.Nonempty ∧ ∀ A,0<h A ↔ C⊆A := by
  classical
  choose m large fit using roots
  let s := fun n ↦ 1/(m n:ℝ)
  have sp (n) : 0<s n := by
    dsimp [s]
    exact one_div_pos.mpr (by exact_mod_cast (Nat.zero_le n).trans_lt (large n))
  have small : Tendsto s atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ (sp n).le) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n; apply one_div_le_one_div_of_le (by positivity); exact_mod_cast large n
  have realFit (t : ℝ) (tp : 0<t) : feasible (fun A ↦ h A^t) := by
    let k := fun n ↦ ⌊t/s n⌋₊+1
    let z := fun n ↦ s n*(k n : ℝ)
    have bounds (n) : t≤z n ∧ z n≤t+s n := by
      have L := Nat.floor_le (div_nonneg tp.le (sp n).le)
      have U := Nat.lt_floor_add_one (t/s n)
      have l := (le_div_iff₀ (sp n)).mp L
      have u := (div_lt_iff₀ (sp n)).mp U
      dsimp [z,k]; push_cast; constructor <;> linarith only [l,u]
    have lim : Tendsto z atTop (𝓝 t) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n ↦ (bounds
          n).1) (fun n ↦ (bounds n).2)
      simpa using (tendsto_const_nhds (x := t)).add small
    refine closedLaw.mem_of_tendsto (b := atTop (α := ℕ)) (f := fun n A ↦ h A^z n)
        (tendsto_pi_nhds.mpr ?_) ?_
    · intro A; by_cases hz : h A=0
      · simp [hz,zero_rpow tp.ne',fun n ↦ zero_rpow (tp.trans_le (bounds n).1).ne']
      · exact (continuousAt_const_rpow hz).tendsto.comp lim
    · apply Eventually.of_forall; intro n
      change feasible (fun A ↦ h A ^ z n)
      simpa only [z,Real.rpow_mul (hn _),Real.rpow_natCast] using natPowers (fun A ↦ h A^s n)
          (fit n) (k n)
  let e := fun A ↦ if 0<h A then (1:ℝ) else 0
  have entrance : feasible e := by
    refine closedLaw.mem_of_tendsto (b := atTop (α := ℕ)) (f := fun n A ↦ h A^s n)
        (tendsto_pi_nhds.mpr ?_) (Eventually.of_forall fit)
    intro A; by_cases hp : 0<h A
    · simpa [e,hp,Function.comp_def] using (continuousAt_const_rpow hp.ne' (b :=
        0)).tendsto.comp small
    · have hz := le_antisymm (le_of_not_gt hp) (hn A)
      simp [e,hz,fun n ↦ zero_rpow (sp n).ne']
  obtain ⟨p,np,total,obs⟩ := entrance
  obtain ⟨C,pc⟩ : ∃ C,0<p C := by
    by_contra! no; have all C := le_antisymm (no C) (np C); simp [all] at total
  have exactC A : 0<h A ↔ C⊆A := by
    constructor
    · intro yes; by_contra miss
      have add : (∑ S∈insert C A.powerset,p S)≤∑ S,p S := sum_le_univ_sum_of_nonneg (fun S ↦ np S)
      rw [sum_insert (by simpa using miss),obs,total] at add; simp [e,yes] at add; linarith
    · intro inc
      have lower := single_le_sum (fun S (_ : S∈A.powerset) ↦ np S) (mem_powerset.mpr inc)
      rw [obs] at lower; by_contra! no; simp [e,not_lt.mpr no] at lower; linarith
  refine ⟨realFit,C,nonempty_iff_ne_empty.mpr ?_,exactC⟩; intro zero
  have z := (exactC ∅).mpr (by simp [zero]); linarith only [z,empty]

end MathlibExt.Probability.EmptyFreeUnionSubdivision
