/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic

open Finset Submodule
namespace InformationTheory.KilledAudit

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For an arbitrary real table `K` on a finite state set, `step K f i = ∑ j, K i j * f j`:
the table `K` applied to the vector `f`. -/
@[expose] public noncomputable def step (K : I → I → ℝ) (f : I → ℝ) (i : I) := ∑ j, K i j * f j

/-- For an arbitrary real table `K` on a finite state set, `survive K n` is `K ^ n` applied to
the all-ones vector: `survive K 0 = 1` and `survive K (n + 1) = step K (survive K n)`. When `K`
has nonnegative entries and row sums at most 1, `survive K n i` is the probability that the walk
started at `i` is still among the transient states after `n` steps. -/
@[expose] public noncomputable def survive (K : I → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n+1 => step K (survive K n)

/-- Each transient edge has positive probability, and each row has positive exit probability. -/
@[expose] public def good (K : I → I → ℝ) : Prop := (∀ i j, 0 < K i j) ∧ ∀ i, (∑ j, K i j) < 1

/-- Coordinate indicator for a named destination. -/
@[expose] public def unitV (j : I) : I → ℝ := Pi.single j (1 : ℝ)

/-- Linear span of survival readings and the indicators of destinations already audited. -/
@[expose] public noncomputable def reading (K : I → I → ℝ) (fixed : Set I) : Submodule ℝ (I → ℝ) :=
  span ℝ (Set.range (survive K) ∪ unitV '' fixed)

private noncomputable def lin (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, u j * v j
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

private theorem represent (l : (I → ℝ) →ₗ[ℝ] ℝ) (v : I → ℝ) :
    ∑ j, l (unitV j) * v j = l v := by
  have e : ∑ j, (v j) • unitV j = v := by
    ext i; simp [unitV, Finset.sum_apply, Pi.single_apply]
  calc
    _ = l (∑ j, (v j) • unitV j) := by simp [mul_comm]
    _ = _ := congrArg l e

/-- **A marked transition is identifiable from survival times exactly on an observable subspace.**
The state set is finite. Every live transition has positive probability and every row has
positive probability of exiting at the next step. All rows except one are held fixed. In the
remaining row some destination probabilities are already known. Its marked probability agrees
in every such strictly positive rival with the same survival probabilities from every state at
every horizon exactly when the marked coordinate vector lies in the span of these survival
vectors and the known destination indicators.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, Exercise II.3, p. 265, for the finite transition-matrix model. Proved here:
the marked-entry criterion for a killed walk, including a positive rival changing one row.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem _root_.InformationTheory.killed_kernel_row_identification
    (K : I → I → ℝ) (hk : good K) (o mark : I)
    (frozen : Set I) :
    unitV mark ∈ reading K frozen ↔
      ∀ H : I → I → ℝ, good H → (∀ j ∈ frozen, H o j = K o j) →
      (∀ i, i ≠ o → H i = K i) → (∀ n, survive H n = survive K n) → H o mark = K o mark := by
  classical
  constructor
  · intro hm H _ hf _ hs
    let d := fun j => H o j - K o j
    have hle : reading K frozen ≤ LinearMap.ker (lin d) := by
      apply span_le.mpr
      rintro v (⟨n,rfl⟩ | ⟨j,hj,rfl⟩)
      · have h := congrFun (hs (n+1)) o
        change step H (survive H n) o = step K (survive K n) o at h
        rw [hs n] at h
        change ∑ j, (H o j - K o j) * survive K n j = 0
        simpa [step, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h
      · change ∑ k, (H o k-K o k) * unitV j k = 0
        simp [unitV, Pi.single_apply, hf j hj]
    have hu := hle hm
    change ∑ k, (H o k-K o k) * unitV mark k = 0 at hu
    apply sub_eq_zero.mp
    simpa [unitV,Pi.single_apply] using hu
  · contrapose!
    intro hm
    obtain ⟨l,hl,hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
    have zero {v : I → ℝ} (h : v ∈ reading K frozen) : l v = 0 := by
      have h' : l v ∈ (reading K frozen).map l := ⟨v,h,rfl⟩
      simpa [hbot] using h'
    have anni (n : ℕ) : l (survive K n) = 0 := zero (subset_span (Or.inl ⟨n,rfl⟩))
    have hf {j} (hj : j ∈ frozen) : l (unitV j) = 0 := zero (subset_span (Or.inr ⟨j,hj,rfl⟩))
    let w := fun j => l (unitV j)
    have sw : ∑ j, w j = 0 := by
      simpa [w, survive] using (represent l (survive K 0)).trans (anni 0)
    let b := fun j => K o j / (|w j|+1)
    let bset := Finset.univ.image b
    have hbset : bset.Nonempty := ⟨b o, mem_image_of_mem _ (mem_univ _)⟩
    let e := bset.min' hbset
    have ep : 0 < e := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem bset hbset)
      change 0 < bset.min' hbset
      rw [← hi]; exact div_pos (hk.1 o i) (by positivity)
    have safe (j : I) : e * |w j| < K o j := by
      have hj : e ≤ b j := Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ _))
      have hmul := (le_div_iff₀ (by positivity : 0 < |w j|+1)).mp hj
      linarith [mul_add e |w j| 1]
    let H := fun i j => if i=o then K i j + e*w j else K i j
    have same (v : I → ℝ) (hv : l v=0) : step H v = step K v := by
      funext i
      by_cases hi : i=o
      · subst i
        simp [step,H,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,w,represent,hv]
      · simp [step,H,hi]
    refine ⟨H,⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro i j
      by_cases hi : i=o
      · subst i; simp only [H,ite_true]
        have hab : 0 ≤ |w j| + w j := by linarith [neg_abs_le (w j)]
        nlinarith [safe j,mul_nonneg ep.le hab]
      · simpa [H,hi] using hk.1 i j
    · intro i
      by_cases hi : i=o
      · subst i; simpa [H,Finset.sum_add_distrib,← Finset.mul_sum,sw] using hk.2 o
      · simpa [H,hi] using hk.2 i
    · intro j hj; simp [H,w,hf hj]
    · intro i hi; simp [H,hi]
    · intro n; induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (step H) ih).trans (same _ (anni n))
    · simpa [H,w,ep.ne'] using hl

end InformationTheory.KilledAudit
