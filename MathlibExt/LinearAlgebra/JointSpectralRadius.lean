/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Joint spectral radius of a finite family of real matrices -/

public section

noncomputable section

open Filter
open scoped Matrix.Norms.Operator Topology

namespace Matrix

local notation "Sq" d:max => Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ

variable {d : ℕ} {ι : Type*}

private def wordProduct (A : ι → Sq d) {k : ℕ} (w : Fin k → ι) : Sq d :=
  (List.ofFn (fun j ↦ A (w j))).reverse.prod

private theorem wordProduct_add (A : ι → Sq d) {m n : ℕ} (w : Fin (m + n) → ι) :
    wordProduct A w =
      wordProduct A (fun j : Fin n ↦ w (Fin.natAdd m j)) *
      wordProduct A (fun j : Fin m ↦ w (Fin.castAdd n j)) := by
  simp only [wordProduct, List.ofFn_add, List.reverse_append, List.prod_append,
    Fin.castAdd, Fin.castLE]

variable [Fintype ι] [Nonempty ι]

private def maxWordNorm (p : Sq d → ℝ) (A : ι → Sq d) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : Fin k → ι ↦ p (wordProduct A w))

private theorem le_maxWordNorm (p : Sq d → ℝ) (A : ι → Sq d) {k : ℕ} (w : Fin k → ι) :
    p (wordProduct A w) ≤ maxWordNorm p A k :=
  Finset.le_sup' (fun v : Fin k → ι ↦ p (wordProduct A v)) (Finset.mem_univ w)

private theorem maxWordNorm_nonneg (p : Seminorm ℝ (Sq d)) (A : ι → Sq d) (k : ℕ) :
    0 ≤ maxWordNorm p A k :=
  (apply_nonneg p (wordProduct A (Classical.choice inferInstance : Fin k → ι))).trans
    (le_maxWordNorm p A _)

private theorem maxWordNorm_submultiplicative (A : ι → Sq d) :
    Submultiplicative (maxWordNorm norm A) := by
  intro m n
  apply Finset.sup'_le
  intro w _
  rw [wordProduct_add]
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm (maxWordNorm norm A m)]
  exact mul_le_mul (le_maxWordNorm norm A _) (le_maxWordNorm norm A _) (norm_nonneg _)
    (maxWordNorm_nonneg (normSeminorm ℝ _) A n)

/-- **Joint spectral radius of a finite matrix family.** For a nonempty finite family $A$ of
real square matrices of dimension $d+1$, take the limit as $k$ tends to infinity of the
$k$th root of the maximum $\ell^\infty$ operator norm of $A_{i_k}\cdots A_{i_1}$ over words
of length $k$. The convergence theorem shows that any real matrix norm gives the same limit.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems* (§2, Definition 2, (4), p. 8)][ahmadi2016lyapunov]. -/
def jointSpectralRadius (A : ι → Sq d) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ maxWordNorm norm A k ^ (k : ℝ)⁻¹)

private theorem tendsto_operator (A : ι → Sq d) :
    Tendsto (fun k : ℕ ↦ maxWordNorm norm A k ^ (k : ℝ)⁻¹) atTop (𝓝 (jointSpectralRadius A)) :=
  tendsto_nhds_limUnder ⟨_, (maxWordNorm_submultiplicative A).tendsto_lim
    (maxWordNorm_nonneg (normSeminorm ℝ _) A)⟩

-- A separate carrier lets the two norms have their own topology and instances.
private def NormCopy (V : Type*) := V

private instance {V : Type*} [AddCommGroup V] : AddCommGroup (NormCopy V) :=
  inferInstanceAs (AddCommGroup V)

private instance {V : Type*} [AddCommGroup V] [Module ℝ V] : Module ℝ (NormCopy V) :=
  inferInstanceAs (Module ℝ V)

private def normCopyEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] : NormCopy V ≃ₗ[ℝ] V :=
  LinearEquiv.refl ℝ V

private theorem norm_comparison {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (p : Seminorm ℝ V) (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ (∀ x, p x ≤ c * ‖x‖) ∧ ∀ x, ‖x‖ ≤ e * p x := by
  let equiv := normCopyEquiv V
  let q := p.comp equiv.toLinearMap
  let qNorm : AddGroupNorm (NormCopy V) :=
    { q.toAddGroupSeminorm with
      eq_zero_of_map_eq_zero' := fun x hx ↦ equiv.injective ((hp _ hx).trans equiv.map_zero.symm) }
  let : NormedAddCommGroup (NormCopy V) := qNorm.toNormedAddCommGroup
  have hnorm (x : NormCopy V) : ‖x‖ = p (equiv x) := by
    exact Seminorm.comp_apply p equiv.toLinearMap x
  let : NormedSpace ℝ (NormCopy V) := ⟨fun c x ↦ by
    change q (c • x) ≤ ‖c‖ * q x
    exact le_of_eq (map_smul_eq_mul q c x)⟩
  let : FiniteDimensional ℝ (NormCopy V) := equiv.symm.finiteDimensional
  let f := equiv.symm.toLinearMap.toContinuousLinearMap
  let g := equiv.toLinearMap.toContinuousLinearMap
  refine ⟨max 1 ‖f‖, max 1 ‖g‖, zero_lt_one.trans_le (le_max_left ..),
    zero_lt_one.trans_le (le_max_left ..), fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := f.le_opNorm x
    change ‖equiv.symm x‖ ≤ _ at h
    rw [hnorm, equiv.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg x))
  · have h := g.le_opNorm (equiv.symm x)
    change ‖equiv (equiv.symm x)‖ ≤ _ at h
    rw [hnorm, equiv.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (apply_nonneg p x))

private theorem maxWordNorm_le_mul {p q : Sq d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ M, p M ≤ c * q M) (A : ι → Sq d) (k : ℕ) :
    maxWordNorm p A k ≤ c * maxWordNorm q A k := by
  exact Finset.sup'_le _ _ fun w _ ↦ (h _).trans
    (mul_le_mul_of_nonneg_left (le_maxWordNorm q A w) hc)

private theorem tendsto_inv_natCast_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
  ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero c)).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- **Convergence and norm independence of the joint spectral radius.** For a nonempty finite
family $A$ of real square matrices of dimension $d+1$, and any real matrix norm $p$ (a
seminorm vanishing only at zero), the $k$th root of the maximum of $p(A_{i_k}\cdots A_{i_1})$
over words of length $k$ tends to the joint spectral radius of $A$. No multiplicative
inequality is required of $p$.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems* (§2, Definition 2, p. 8)][ahmadi2016lyapunov]. -/
theorem tendsto_jointSpectralRadius (A : ι → Sq d) (p : Seminorm ℝ (Sq d))
    (hp : ∀ M, p M = 0 → M = 0) :
    Tendsto (fun k : ℕ ↦
      (Finset.univ.sup' Finset.univ_nonempty
        (fun w : Fin k → ι ↦ p (List.ofFn (fun j ↦ A (w j))).reverse.prod)) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius A)) := by
  change Tendsto (fun k : ℕ ↦ maxWordNorm p A k ^ (k : ℝ)⁻¹) atTop _
  obtain ⟨c, e, hc, he, hpc, hne⟩ := norm_comparison p hp
  have hq := tendsto_operator A
  have hUpper := (tendsto_inv_natCast_rpow hc).mul hq
  have hLower := (tendsto_inv_natCast_rpow (inv_pos.mpr he)).mul hq
  rw [one_mul] at hUpper hLower
  have hn (k : ℕ) : 0 ≤ maxWordNorm (norm : Sq d → ℝ) A k :=
    maxWordNorm_nonneg (normSeminorm ℝ _) A k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLower hUpper
  · intro k
    change e⁻¹ ^ (k : ℝ)⁻¹ * maxWordNorm norm A k ^ (k : ℝ)⁻¹ ≤ _
    rw [← Real.mul_rpow (inv_nonneg.mpr he.le) (hn k)]
    apply Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr he.le) (hn k)) _
      (inv_nonneg.mpr (Nat.cast_nonneg k))
    rw [← div_eq_inv_mul, div_le_iff₀ he, mul_comm]
    exact maxWordNorm_le_mul he.le hne A k
  · intro k
    change _ ≤ c ^ (k : ℝ)⁻¹ * maxWordNorm norm A k ^ (k : ℝ)⁻¹
    rw [← Real.mul_rpow hc.le (hn k)]
    exact Real.rpow_le_rpow (maxWordNorm_nonneg p A k) (maxWordNorm_le_mul hc.le hpc A k)
      (inv_nonneg.mpr (Nat.cast_nonneg k))

end Matrix
