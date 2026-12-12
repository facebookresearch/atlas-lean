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
# Stationary laws with edge-dependent transit times

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed multigraph walks and transition matrices, pp. 35–37. Vadhan gives the finite walk
transition model. The split-edge phase balances, stationary lift and inverse normalization are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EdgeTransitStationaryLift
open Finset
variable {I : Type*} [Fintype I]

/-- **Stationary balance with edge transit phases.** Each step from $i$ to $j$
passes through $d_{ij}$ private phases before arrival. The variables are vertex masses
and phase masses indexed from zero; values beyond the last phase are not observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed multigraph walks and transition matrices, pp. 35–37. Vadhan describes
transitions of finite walks. The inserted edge delays and their phase balance equations are
specified here. -/
def balanced (P : I → I → ℝ) (d : I → I → ℕ) (v : I → ℝ) (h : I → I → ℕ → ℝ) :=
  (∀ i j k, k < d i j → h i j k = if k=0 then v i*P i j else h i j (k-1)) ∧
    ∀ j, (∑ i,if d i j=0 then v i*P i j else h i j (d i j-1))=v j

/-- **Invariant-law lift and inverse for deterministic edge delays.** For a finite
transition table, the balance equations force every occupied phase along an edge to
carry its departure flow. For a normalized invariant vertex law $p$, write $Z$ for one
plus its mean number of extra phases per trip. Every normalized expanded law with
conditional vertex law $p$ has vertex masses $p/Z$ and the corresponding phase flows.
Conversely these coordinates give a normalized invariant expanded law. Every normalized
nonnegative balanced table has positive vertex mass and hence admits this conditioning.
No irreducibility or uniqueness of stationary laws is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed multigraph walks and transition matrices, pp. 35–37. Vadhan studies finite walks
through their transition matrices. The invariant-law correspondence for edge-dependent transit
durations is proved here. -/
theorem classify (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (d : I → I → ℕ) :
    let flow := fun (v : I → ℝ) i j ↦ v i*P i j
    let Z := fun (p : I → ℝ) ↦ 1+∑ i,∑ j,(d i j:ℝ)*flow p i j
    let mass := fun (v : I → ℝ) (h : I → I → ℕ → ℝ) ↦
      (∑ i,v i)+∑ i,∑ j,∑ k ∈ range (d i j),h i j k
    (∀ v h,balanced P d v h ↔ (∀ j,(∑ i,flow v i j)=v j) ∧
      ∀ i j k,k<d i j → h i j k=flow v i j) ∧
      (∀ (p : I → ℝ),(∀ i,0≤p i) → (∑ i,p i)=1 → (∀ j,(∑ i,flow p i j)=p j) →
        let v := fun i ↦ p i/Z p; let h := fun i j (_ : ℕ) ↦ flow v i j
        0<Z p ∧ balanced P d v h ∧ mass v h=1) ∧
      ∀ v h,(∀ i,0≤v i) → balanced P d v h → mass v h=1 →
        let s := ∑ i,v i; let p := fun i ↦ v i/s
        0<s ∧ (∑ i,p i)=1 ∧ (∀ j,(∑ i,flow p i j)=p j) ∧ s*Z p=1 := by
  intro flow Z mass
  have iffBal v h : balanced P d v h ↔ (∀ j,(∑ i,flow v i j)=v j) ∧
      ∀ i j k,k<d i j → h i j k=flow v i j := by
    constructor
    · rintro ⟨phase,vertex⟩
      have constant i j k (hk : k<d i j) : h i j k=flow v i j := by
        induction k with
        | zero => simpa only [ite_true] using phase i j 0 hk
        | succ k ih => rw [phase _ _ _ hk]; simpa using ih (by omega)
      refine ⟨?_,constant⟩; intro j; rw [← vertex j]; apply sum_congr rfl; intro i _
      split_ifs with z; · rfl
      exact (constant _ _ _ (by omega)).symm
    · rintro ⟨vertex,constant⟩; constructor
      · intro i j k hk; rw [constant _ _ _ hk]; split_ifs with z; · rfl
        exact (constant _ _ _ (by omega)).symm
      · intro j; rw [← vertex j]; apply sum_congr rfl; intro i _; split_ifs with z; · rfl
        exact constant _ _ _ (by omega)
  have total v h (ok : balanced P d v h) : mass v h=(∑ i,v i)+∑ i,∑ j,(d i j:ℝ)*flow v i j := by
    have term i j : (∑ k ∈ range (d i j),h i j k)=(d i j:ℝ)*flow v i j := by
      rw [sum_congr rfl (fun k hk ↦ ((iffBal _ _).mp ok).2 i j k (mem_range.mp hk))]; simp
    dsimp only [mass]; simp_rw [term]
  have scale v (a : ℝ) i j : flow (fun k ↦ v k/a) i j=flow v i j/a := by dsimp [flow]; ring
  refine ⟨iffBal,?_,?_⟩
  · intro p pos norm fix v h
    have zp : 0<Z p := by
      dsimp only [Z]; apply add_pos_of_pos_of_nonneg zero_lt_one
      exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pos i) (nn i j))
    have bal : balanced P d v h := (iffBal _ _).mpr ⟨fun j ↦ by
      dsimp only [v]; simp_rw [scale,← sum_div,fix],fun _ _ _ _ ↦ rfl⟩
    refine ⟨zp,bal,?_⟩; rw [total _ _ bal]; dsimp only [v]
    simp_rw [scale,mul_div_assoc',← sum_div,norm]
    rw [← add_div]; exact div_self zp.ne'
  · intro v h vn bal norm s p
    have norm' := (total _ _ bal).symm.trans norm
    have sp : 0<s := by
      by_contra! no; have zero : s=0 := le_antisymm no (sum_nonneg fun i _ ↦ vn i)
      have all i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ vn i)).mp zero i (mem_univ _)
      simp [flow,all] at norm'
    refine ⟨sp,by dsimp only [p]; rw [← sum_div]; exact div_self sp.ne',?_,?_⟩
    · intro j; dsimp only [p]; simp_rw [scale,← sum_div,((iffBal _ _).mp bal).1]
    · dsimp only [Z,p]; simp_rw [scale,mul_div_assoc',← sum_div]; field_simp [sp.ne']; linarith

end MathlibExt.Probability.EdgeTransitStationaryLift
