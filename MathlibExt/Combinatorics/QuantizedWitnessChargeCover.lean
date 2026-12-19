/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite menus for approximate witness-count correction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples assignment-witness pairs. The
multiplicity-dependent relative-error menu and its packing certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.QuantizedWitnessChargeCover
open Finset

/-- **Relative-error validity for one charge shared by all occurrences of an object.**
A multiplicity $m$ and a charge $c$ give total credit $mc$ toward one covered object. The
tolerance bounds this total on both sides. The formulation also applies to positive weighted
multiplicities rather than only integer witness counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples clause-assignment occurrences. The
tolerance requirement for common occurrence charges is defined here. -/
def accepts (ε m c : ℝ) := 1-ε ≤ m*c ∧ m*c ≤ 1+ε

/-- **The minimum charge-menu size equals a multiplicative packing number.**
Fix finitely many strictly positive possible multiplicities and a tolerance in $[0,1)$.
There are a menu covering every multiplicity and a subset of equal cardinality such that
no one charge covers two different members of the subset. In increasing order two members
are incompatible exactly when the upper tolerance times the smaller is strictly less than
the lower tolerance times the larger. Thus every covering menu, with arbitrary assignments
of counts to charges, needs at least the constructed number of charges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan represents a covered assignment by its
witnessing clauses. Approximate correction with an optimal finite charge menu and its packing
certificate are proved here. -/
theorem menu (S : Finset ℝ) (ε : ℝ) (pos : ∀ x ∈ S, 0 < x) (lo : 0 ≤ ε) (hi : ε < 1) :
    let separate := fun T : Finset ℝ ↦ ∀ x ∈ T,∀ y ∈ T,x<y → (1+ε)*x < (1-ε)*y
    let cover := fun (T C : Finset ℝ) ↦ ∀ x ∈ T,∃ c ∈ C,accepts ε x c
    (∀ x ∈ S,∀ y ∈ S,x ≤ y → ((∃ c,accepts ε x c ∧ accepts ε y c) ↔ (1-ε)*y ≤ (1+ε)*x)) ∧
      ∃ T ⊆ S,∃ C : Finset ℝ,separate T ∧ cover S C ∧ C.card=T.card ∧
        (∀ B,cover S B → C.card ≤ B.card) ∧ ∀ U ⊆ S,separate U → U.card ≤ T.card := by
  classical
  intro separate cover
  have pair x (px : 0 < x) y (py : 0 < y) (xy : x ≤ y) :
      (∃ c,accepts ε x c ∧ accepts ε y c) ↔ (1-ε)*y ≤ (1+ε)*x := by
    constructor
    · rintro ⟨c,ac,bc⟩; exact (mul_le_mul_of_nonneg_right ac.1 py.le).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right bc.2 px.le])
    · intro ok; let c := (1-ε)/x; have pc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hi.le) px.le
      have e : x*c=1-ε := mul_div_cancel₀ _ px.ne'
      refine ⟨c,⟨e.ge,by rw [e]; linarith⟩,⟨?_,?_⟩⟩
      · rw [← e]; exact mul_le_mul_of_nonneg_right xy pc
      · change y*((1-ε)/x) ≤ _; rw [← mul_div_assoc]; apply (div_le_iff₀ px).mpr
        linarith only [ok]
  have lower (T C : Finset ℝ) (sub : T ⊆ S) (sep : separate T) (cov : cover T C) :
      T.card ≤ C.card := by
    choose f mem fit using cov; let assign := fun i : T ↦ (⟨f i i.property,mem i i.property⟩ : C)
    have inj : Function.Injective assign := by
      intro i j eq; apply Subtype.ext; have same := congrArg Subtype.val eq
      change f i i.property=f j j.property at same
      rcases lt_trichotomy (i:ℝ) j with h|h|h
      · exfalso; apply (sep i i.property j j.property h).not_ge
        apply (pair _ (pos _ (sub i.property)) _ (pos _ (sub j.property)) h.le).mp
        exact ⟨_,fit i i.property,same ▸ fit j j.property⟩
      · exact h
      · exfalso; apply (sep j j.property i i.property h).not_ge
        apply (pair _ (pos _ (sub j.property)) _ (pos _ (sub i.property)) h.le).mp
        exact ⟨_,fit j j.property,same ▸ fit i i.property⟩
    simpa using Fintype.card_le_of_injective assign inj
  have build (D : Finset ℝ) (ds : D ⊆ S) : ∃ T ⊆ D,∃ C : Finset ℝ,
      separate T ∧ cover D C ∧ C.card ≤ T.card := by
    induction D using Finset.strongInductionOn
    rename_i D ih
    rcases D.eq_empty_or_nonempty with rfl|non
    · exact ⟨∅,Subset.rfl,∅,by simp [separate],by simp [cover],le_rfl⟩
    let a := D.min' non; have ha := D.min'_mem non; have pa := pos a (ds ha)
    let U := D.filter (fun y ↦ (1+ε)*a < (1-ε)*y)
    have strict : U ⊂ D := filter_ssubset.mpr ⟨a,ha,by nlinarith only [mul_nonneg lo pa.le]⟩
    obtain ⟨T,sub,C,sep,cov,sz⟩ := ih U strict (fun x hx ↦ ds (mem_filter.mp hx).1)
    let c := (1-ε)/a; have ac : a*c=1-ε := mul_div_cancel₀ _ pa.ne'
    have nt : a∉T := by
      intro h; have u := (mem_filter.mp (sub h)).2; nlinarith only [u,mul_nonneg lo pa.le]
    refine ⟨insert a T,insert_subset ha (fun x hx ↦ (mem_filter.mp (sub hx)).1),insert c C,?_,?_,?_⟩
    · intro x hx y hy lt; rcases mem_insert.mp hx with rfl|hx
      · exact (mem_filter.mp (sub ((mem_insert.mp hy).resolve_left lt.ne'))).2
      · rcases mem_insert.mp hy with rfl|hy
        · exact ((D.min'_le x (mem_filter.mp (sub hx)).1).not_gt lt).elim
        · exact sep x hx y hy lt
    · intro y hy; by_cases h : y∈U
      · obtain ⟨d,md,ok⟩ := cov y h; exact ⟨d,mem_insert_of_mem md,ok⟩
      · have lim : (1-ε)*y ≤ (1+ε)*a := le_of_not_gt (fun e ↦ h (mem_filter.mpr ⟨hy,e⟩))
        refine ⟨c,mem_insert_self ..,?_,?_⟩
        · rw [← ac]
          exact mul_le_mul_of_nonneg_right (D.min'_le y hy) (div_nonneg (by linarith) pa.le)
        · change y*((1-ε)/a) ≤ _; rw [← mul_div_assoc]; apply (div_le_iff₀ pa).mpr
          linarith only [lim]
    · rw [card_insert_of_notMem nt]; exact (card_insert_le ..).trans (by omega)
  obtain ⟨T,sub,C,sep,cov,sz⟩ := build S Subset.rfl
  have min := lower T C sub sep (fun x hx ↦ cov x (sub hx))
  exact ⟨fun x hx y hy ↦ pair x (pos _ hx) y (pos _ hy),T,sub,C,sep,cov,le_antisymm sz min,
    fun B h ↦ sz.trans (lower _ _ sub sep (fun x hx ↦ h x (sub hx))),
    fun U us uh ↦ (lower _ _ us uh (fun x hx ↦ cov x (us hx))).trans sz⟩

end MathlibExt.Combinatorics.QuantizedWitnessChargeCover
