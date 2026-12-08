/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PositivePerron
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Open quasispecies systems

An open quasispecies system follows the numbers `u = (u_i)` of `n` types replicating at rates
`m_i`, dying at rates `d_i > 0` and mutating by a column-stochastic matrix `Q`, under the resource
saturation `e^{-γ S(u)}`, `γ > 0`, of the total size `S(u) = ∑_i u_i`:

`u' = e^{-γ S(u)} Q M u - D u`, where `M = diag(m)` and `D = diag(d)`.

Its steady states, the zeros `ū ≥ 0` of the right-hand side, are the solutions of
`D⁻¹ Q M ū = e^{γ S(ū)} ū`, and a nontrivial one has `e^{γ S(ū)} = ∑_i m_i ū_i / ∑_i d_i ū_i`, its
mean fitness. When `D⁻¹ Q M` has positive entries and a positive eigenvector `w` with eigenvalue
`r`, its Perron root, a nontrivial steady state exists exactly when `r > 1`; it is then a positive
multiple of `w` with total size `γ⁻¹ ln r` and mean fitness `r`. If moreover `r > 1` and
`∑_i m_i ≤ K`, every steady state has total size at most `γ⁻¹ ln (K / min_i d_i)`.

## Main definitions

* `Domains.Biology.Dynamics.OpenQuasispecies.openQuasispeciesField`: the right-hand side of the
  system.

## Main results

* `Domains.Biology.Dynamics.OpenQuasispecies.steady_state_perron`: **Steady states of the open
  quasispecies system**.

## Implementation notes

The types form a nonempty finite type `ι`, and `D⁻¹` is the diagonal matrix of the `1 / d_i`. The
hypothesis that `r` is the Perron eigenvalue of `D⁻¹ Q M` is that `r` has an eigenvector with
positive entries; item 3 of the theorem records that `r` is then the Perron root, positive and of
largest modulus among the complex eigenvalues, from `Matrix.IsIrreducible.perron_frobenius`
(`MetaMathlibExt.Matrix.pos_and_norm_le_of_mem_spectrum_of_pos`). The theorem uses neither the
nonnegativity of the mutation probabilities, nor `q_ii > 0`, nor `m_i ≥ 0`: in its second part, the
positive entries of `D⁻¹ Q M` and the column sums of `Q` force `m_i > 0`.

The source's version of `openQuasispeciesField`: Samokhin, Yakushkina and Bratus define the system
for a column-stochastic `Q` with `q_ij ≥ 0` and `q_ii > 0` and for `γ > 0` (Section 1.1, p. 3),
and take `d_i > 0` and `m_i ≥ 0` in Section 2 (p. 6); `openQuasispeciesField` takes any real `Q`,
`m`, `d` and `γ`.

## References

* I. Samokhin, T. Yakushkina and A. S. Bratus, "Open quasispecies systems: new approach to
  evolutionary adaptation", *Chinese Journal of Physics* 77 (2022) 1770–1781, in the numbering
  of arXiv:2011.11742v1 (2020), the version read: Section 1.1, Eqs. (1), (3) and (4),
  pp. 3–4; Section 2, Eqs. (7)–(9) and (12)–(15), Theorems 2.1 and 2.2, pp. 6–9; Appendix A,
  p. 19.
-/

@[expose] public section

open Matrix Finset MetaMathlibExt.Matrix

namespace Domains.Biology.Dynamics.OpenQuasispecies

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Vector field of the open quasispecies system.** For a real square matrix `Q`, real vectors `m`
and `d` and a real number `γ`, the map

`F(u) = e^{-γ S(u)} Q M u - D u`,

where `M = diag(m)`, `D = diag(d)` and `S(u) = ∑_i u_i`.

Source: introduced here, for the open quasispecies system of I. Samokhin, T. Yakushkina and
A. S. Bratus, *Chinese Journal of Physics* 77 (2022) 1770–1781, in the numbering of
arXiv:2011.11742v1, the version read: Section 1.1, Eq. (1), p. 3. The module notes give the
source's version. -/
noncomputable def openQuasispeciesField (Q : Matrix ι ι ℝ) (m d : ι → ℝ) (γ : ℝ) (u : ι → ℝ) :
    ι → ℝ :=
  Real.exp (-(γ * ∑ i, u i)) • ((Q * diagonal m) *ᵥ u) - diagonal d *ᵥ u

-- The entries of `D⁻¹ Q M u`.
private theorem mulVec_apply (Q : Matrix ι ι ℝ) (m d u : ι → ℝ) (i : ι) :
    ((diagonal d⁻¹ * (Q * diagonal m)) *ᵥ u) i = (d i)⁻¹ * ((Q * diagonal m) *ᵥ u) i := by
  rw [← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply]

-- A zero of the field solves the nonlinear eigenproblem, and conversely.
private theorem field_eq_zero_iff {Q : Matrix ι ι ℝ} {m d : ι → ℝ} {γ : ℝ} (hd : ∀ i, 0 < d i)
    (u : ι → ℝ) : openQuasispeciesField Q m d γ u = 0 ↔
      (diagonal d⁻¹ * (Q * diagonal m)) *ᵥ u = Real.exp (γ * ∑ i, u i) • u := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [openQuasispeciesField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    mulVec_apply,
    mulVec_diagonal, Real.exp_neg]
  have hdi := (hd i).ne'
  have he := (Real.exp_pos (γ * ∑ i, u i)).ne'
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

-- Column sums `1` make the total of `Q M u` the total replication `∑ m_i u_i`.
private theorem sum_mulVec {Q : Matrix ι ι ℝ} (hQ : ∀ j, ∑ i, Q i j = 1) (m u : ι → ℝ) :
    ∑ i, ((Q * diagonal m) *ᵥ u) i = ∑ i, m i * u i := by
  simp only [mulVec, dotProduct, mul_diagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hQ j, one_mul]

-- At a zero of the field, `e^{-γ S} ∑ m_i u_i = ∑ d_i u_i`.
private theorem exp_neg_mul_sum {Q : Matrix ι ι ℝ} {m d : ι → ℝ} {γ : ℝ}
    (hQ : ∀ j, ∑ i, Q i j = 1) {u : ι → ℝ} (hu : openQuasispeciesField Q m d γ u = 0) :
    Real.exp (-(γ * ∑ i, u i)) * ∑ i, m i * u i = ∑ i, d i * u i := by
  have h := congrArg (fun v => ∑ i, v i) hu
  simp only [openQuasispeciesField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    mulVec_diagonal,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mulVec hQ, Finset.sum_const_zero] at h
  linarith

omit [DecidableEq ι] in
-- A nonzero nonnegative vector has a positive weighted total for positive weights.
private theorem sum_mul_pos {d u : ι → ℝ} (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u ≠ 0) : 0 < ∑ i, d i * u i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu0
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (hu i))
    ⟨k, Finset.mem_univ k, mul_pos (hd k) (lt_of_le_of_ne (hu k) (Ne.symm hk))⟩

-- Positive entries of `D⁻¹ Q M` and column sums `1` force positive replication rates.
private theorem pos_of_pos [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : ∀ j, ∑ i, Q i j = 1)
    {m d : ι → ℝ} (hd : ∀ i, 0 < d i) (hpos : ∀ i j, 0 < (diagonal d⁻¹ * (Q * diagonal m)) i j)
    (j : ι) : 0 < m j := by
  have h : ∀ i, 0 < Q i j * m j := fun i => by
    have hij := hpos i j
    rw [diagonal_mul, mul_diagonal, Pi.inv_apply] at hij
    exact pos_of_mul_pos_right hij (inv_pos.2 (hd i)).le
  rw [← one_mul (m j), ← hQ j, Finset.sum_mul]
  exact Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

omit [DecidableEq ι] in
-- With `m ≥ 0` and `∑ m_i ≤ K`, `∑ m_i u_i / ∑ d_i u_i ≤ K / min_i d_i`.
private theorem div_le_div_inf' [Nonempty ι] {m d u : ι → ℝ} {K : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hK : ∑ i, m i ≤ K) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0) :
    (∑ i, m i * u i) / ∑ i, d i * u i ≤ K / univ.inf' univ_nonempty d := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ u univ_nonempty
  have hdmin : 0 < univ.inf' univ_nonempty d := (Finset.lt_inf'_iff _).2 fun i _ => hd i
  have hdk : univ.inf' univ_nonempty d ≤ d k := Finset.inf'_le _ (Finset.mem_univ k)
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun i _ => hm i).trans hK
  have hmu : ∑ i, m i * u i ≤ K * u k := by
    calc ∑ i, m i * u i ≤ ∑ i, m i * u k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ i)) (hm i)
      _ = (∑ i, m i) * u k := by rw [Finset.sum_mul]
      _ ≤ K * u k := mul_le_mul_of_nonneg_right hK (hu k)
  have hdu : d k * u k ≤ ∑ i, d i * u i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hd i).le (hu i)) (Finset.mem_univ k)
  rw [div_le_div_iff₀ (sum_mul_pos hd hu hu0) hdmin]
  calc (∑ i, m i * u i) * univ.inf' univ_nonempty d
      ≤ K * u k * univ.inf' univ_nonempty d := mul_le_mul_of_nonneg_right hmu hdmin.le
    _ = K * (univ.inf' univ_nonempty d * u k) := by ring
    _ ≤ K * (d k * u k) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdk (hu k)) hK0
    _ ≤ K * ∑ i, d i * u i := mul_le_mul_of_nonneg_left hdu hK0

/-- **Steady states of the open quasispecies system.** Let `Q` be a real matrix on a nonempty
finite type `ι` whose columns sum to `1`, let `d_i > 0`, `m_i` and `γ > 0` be real numbers, write
`F` for the vector field of the open quasispecies system, `S(u) = ∑_i u_i` and `A = D⁻¹ Q M`.
Then:

1. for every `u`, `F(u) = 0` if and only if `A u = e^{γ S(u)} u`;
2. every nonzero `u ≥ 0` with `F(u) = 0` has `e^{γ S(u)} = ∑_i m_i u_i / ∑_i d_i u_i`;

and if moreover `A` has positive entries and `A w = r w` for a vector `w` with positive entries,
then:

3. `r > 0`, and every complex eigenvalue `μ` of `A` has `‖μ‖ ≤ r`;
4. for every `η > 1`, there is exactly one nonzero `u ≥ 0` with `F(u) = 0` and
   `S(u) = γ⁻¹ ln η` if and only if `r = η`;
5. there is a nonzero `u ≥ 0` with `F(u) = 0` if and only if `r > 1`;
6. every nonzero `u ≥ 0` with `F(u) = 0` is `c w` for some `c > 0`, with `S(u) = γ⁻¹ ln r` and
   `∑_i m_i u_i / ∑_i d_i u_i = r`;
7. if `∑_i m_i ≤ K` and `r > 1`, every `u ≥ 0` with `F(u) = 0` has `S(u) ≤ γ⁻¹ ln (K / ď)`,
   where `ď = min_i d_i`.

The source's version: Samokhin, Yakushkina and Bratus take `q_ij ≥ 0` and `q_ii > 0`, and
`m_i ≥ 0` throughout. Their Theorem 2.1 states item 4 with "a unique non-trivial solution …
exists if and only if λ(τ) = η > 1", for `λ` the maximal positive eigenvalue of `A`, and their
Theorem 2.2 states item 7 for every landscape with `∑_i m_i ≤ K` along an evolutionary time.

Source: I. Samokhin, T. Yakushkina and A. S. Bratus, *Chinese Journal of Physics* 77 (2022)
1770–1781, in the numbering of arXiv:2011.11742v1, the version read: Section 1.1, Eq. (4), p. 4,
for item 1; Section 2, Eqs. (7)–(9), pp. 6–7, for item 2; Theorem 2.1 and its proof in
Appendix A, pp. 8 and 19, for item 4; Theorem 2.2 with Eq. (15), pp. 8–9, for item 7. Derived
here: items 3, 5 and 6. -/
theorem steady_state_perron [Nonempty ι] {Q : Matrix ι ι ℝ} {m d : ι → ℝ} {γ : ℝ}
    (hQ : ∀ j, ∑ i, Q i j = 1) (hd : ∀ i, 0 < d i) (hγ : 0 < γ) :
    (∀ u, openQuasispeciesField Q m d γ u = 0 ↔
      (diagonal d⁻¹ * (Q * diagonal m)) *ᵥ u = Real.exp (γ * ∑ i, u i) • u) ∧
    (∀ u, (∀ i, 0 ≤ u i) → u ≠ 0 → openQuasispeciesField Q m d γ u = 0 →
      Real.exp (γ * ∑ i, u i) = (∑ i, m i * u i) / ∑ i, d i * u i) ∧
    ((∀ i j, 0 < (diagonal d⁻¹ * (Q * diagonal m)) i j) → ∀ (r : ℝ) (w : ι → ℝ),
      (∀ i, 0 < w i) → (diagonal d⁻¹ * (Q * diagonal m)) *ᵥ w = r • w →
      (0 < r ∧ ∀ μ ∈ spectrum ℂ ((diagonal d⁻¹ * (Q * diagonal m)).map (algebraMap ℝ ℂ)),
        ‖μ‖ ≤ r) ∧
      (∀ η, 1 < η → ((∃! u, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ openQuasispeciesField Q m d γ u = 0 ∧
          ∑ i, u i = γ⁻¹ * Real.log η) ↔ r = η)) ∧
      ((∃ u, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ openQuasispeciesField Q m d γ u = 0) ↔ 1 < r) ∧
      (∀ u, (∀ i, 0 ≤ u i) → u ≠ 0 → openQuasispeciesField Q m d γ u = 0 →
        (∃ c : ℝ, 0 < c ∧ u = c • w) ∧ ∑ i, u i = γ⁻¹ * Real.log r ∧
          (∑ i, m i * u i) / ∑ i, d i * u i = r) ∧
      (∀ K, ∑ i, m i ≤ K → 1 < r → ∀ u, (∀ i, 0 ≤ u i) →
        openQuasispeciesField Q m d γ u = 0 →
          ∑ i, u i ≤ γ⁻¹ * Real.log (K / univ.inf' univ_nonempty d))) := by
  -- item 2, at every nonzero nonnegative steady state
  have hmean : ∀ u, (∀ i, 0 ≤ u i) → u ≠ 0 → openQuasispeciesField Q m d γ u = 0 →
      Real.exp (γ * ∑ i, u i) = (∑ i, m i * u i) / ∑ i, d i * u i := fun u hu hu0 hF => by
    have h := exp_neg_mul_sum hQ hF
    have hpos := sum_mul_pos hd hu hu0
    rw [Real.exp_neg] at h
    rw [eq_div_iff hpos.ne']
    have he := (Real.exp_pos (γ * ∑ i, u i)).ne'
    field_simp at h
    linarith
  refine ⟨field_eq_zero_iff hd, hmean, fun hpos r w hw hAw => ?_⟩
  -- the nonzero nonnegative steady states are the positive multiples of `w` with `e^{γ S} = r`
  have key : ∀ u, (∀ i, 0 ≤ u i) → u ≠ 0 → openQuasispeciesField Q m d γ u = 0 →
      Real.exp (γ * ∑ i, u i) = r ∧ ∃ c : ℝ, 0 < c ∧ u = c • w := fun u hu hu0 hF =>
    eigenvalue_eq_and_exists_pos_smul_of_pos hpos hw hAw hu hu0 ((field_eq_zero_iff hd u).1 hF)
  have hsum_pos : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 → 0 < ∑ i, u i := fun u hu hu0 => by
    simpa using sum_mul_pos (fun _ => one_pos) hu hu0
  have hw0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) univ_nonempty
  -- the multiple of `w` with total size `t > 0`
  have hbuild : ∀ t, 0 < t → Real.exp (γ * t) = r →
      (∀ i, 0 ≤ ((t / ∑ i, w i) • w) i) ∧ (t / ∑ i, w i) • w ≠ 0 ∧
        openQuasispeciesField Q m d γ ((t / ∑ i, w i) • w) = 0 ∧
          ∑ i, ((t / ∑ i, w i) • w) i = t := by
    intro t ht hr
    have hS : ∑ i, ((t / ∑ i, w i) • w) i = t := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      field_simp
    refine ⟨fun i => mul_nonneg (div_pos ht hw0).le (hw i).le, fun h => ?_, ?_, hS⟩
    · have := congrFun h (Classical.arbitrary ι)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_pos (div_pos ht hw0) (hw _)).ne' this
    · rw [field_eq_zero_iff hd, hS, hr, mulVec_smul, hAw, smul_comm]
  refine ⟨pos_and_norm_le_of_mem_spectrum_of_pos hpos hw hAw, ?_, ?_, ?_, ?_⟩
  · -- item 4
    intro η hη
    have ht : 0 < γ⁻¹ * Real.log η := mul_pos (inv_pos.2 hγ) (Real.log_pos hη)
    have hexp : Real.exp (γ * (γ⁻¹ * Real.log η)) = η := by
      rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, Real.exp_log (by linarith)]
    constructor
    · rintro ⟨u, ⟨hu, hu0, hF, hS⟩, -⟩
      rw [← (key u hu hu0 hF).1, hS, hexp]
    · intro hr
      obtain ⟨h1, h2, h3, h4⟩ := hbuild _ ht (hexp.trans hr.symm)
      refine ⟨_, ⟨h1, h2, h3, h4⟩, fun v ⟨hv, hv0, hF, hS⟩ => ?_⟩
      obtain ⟨-, c, -, rfl⟩ := key v hv hv0 hF
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hS
      rw [eq_div_iff hw0.ne']
      exact hS
  · -- item 5
    constructor
    · rintro ⟨u, hu, hu0, hF⟩
      rw [← (key u hu hu0 hF).1]
      exact Real.one_lt_exp_iff.2 (mul_pos hγ (hsum_pos u hu hu0))
    · intro hr
      have ht : 0 < γ⁻¹ * Real.log r := mul_pos (inv_pos.2 hγ) (Real.log_pos hr)
      obtain ⟨h1, h2, h3, -⟩ := hbuild _ ht (by
        rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, Real.exp_log (by linarith)])
      exact ⟨_, h1, h2, h3⟩
  · -- item 6
    intro u hu hu0 hF
    obtain ⟨hr, hc⟩ := key u hu hu0 hF
    refine ⟨hc, ?_, (hmean u hu hu0 hF).symm.trans hr⟩
    rw [← hr, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  · -- item 7
    intro K hK hr u hu hF
    have hm : ∀ i, 0 ≤ m i := fun i => (pos_of_pos hQ hd hpos i).le
    have hwne : w ≠ 0 := fun h0 => (hw (Classical.arbitrary ι)).ne' (congrFun h0 _)
    have hrK : r ≤ K / univ.inf' univ_nonempty d := by
      have hratio : (∑ i, m i * w i) / ∑ i, d i * w i = r := by
        have hcomp : ∀ i, ((Q * diagonal m) *ᵥ w) i = r * (d i * w i) := fun i => by
          have h := congrFun hAw i
          rw [mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
          calc ((Q * diagonal m) *ᵥ w) i = d i * ((d i)⁻¹ * ((Q * diagonal m) *ᵥ w) i) := by
                field_simp [(hd i).ne']
            _ = d i * (r * w i) := by rw [h]
            _ = r * (d i * w i) := by ring
        rw [div_eq_iff (sum_mul_pos hd (fun i => (hw i).le) hwne).ne', ← sum_mulVec hQ m w,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hcomp i
      rw [← hratio]
      exact div_le_div_inf' hm hK hd (fun i => (hw i).le) hwne
    by_cases hu0 : u = 0
    · subst hu0
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      exact mul_nonneg (inv_pos.2 hγ).le (Real.log_nonneg (by linarith))
    · have hexp := (hmean u hu hu0 hF).trans_le (div_le_div_inf' hm hK hd hu hu0)
      rw [le_inv_mul_iff₀ hγ]
      calc γ * ∑ i, u i = Real.log (Real.exp (γ * ∑ i, u i)) := (Real.log_exp _).symm
        _ ≤ Real.log (K / univ.inf' univ_nonempty d) :=
          Real.log_le_log (Real.exp_pos _) hexp

end Domains.Biology.Dynamics.OpenQuasispecies
