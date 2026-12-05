/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
public import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Decay-rate certificates for the network SIS and two-class COVID-19 models

Locations `i ∈ ι` have infected fractions `x_i(t) ∈ [0, 1]` that evolve by the network SIS model
`x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i`, with transmission rate `β`, recovery rate `γ` and a
mixing matrix `A = (a_ij)` with nonnegative entries. This is the network Levins system of
`Domains.Biology.Ecology.LevinsNetwork` with colonization matrix `β A` and extinction rates `γ`, so
its solutions on `[0, ∞)` are `LevinsNetwork.IsSolution (β • A) (fun _ => γ)`. When residents of
location `i` spend the fraction `τ_il` of their time at location `l` and location `j` has population
`N_j`, infection acquired in proportion to the prevalence among those present gives the mixing
matrix `a_ij = ∑_l τ_il τ_jl N_j / ∑_k N_k τ_kl` (`mixingMatrix`).

For a matrix `P` with nonnegative off-diagonal entries and strongly connected off-diagonal support,
`λ_max(P)` is its Perron root, the largest real part of a complex eigenvalue of `P`
(`MetaMathlibExt.Matrix.IsSupportIrreducible.forall_re_le_iff`). The theorems of this file write
`λ_max(P) ≤ -α` as "every complex eigenvalue of `P` has real part at most `-α`" and `λ_max(P) > -α`
as "some complex eigenvalue of `P` has real part greater than `-α`".

## Main results

* `mixingMatrix_eq_mul`: the mixing matrix factors as `A = C Bᵀ` with `C = τ` and `Bᵀ = D₁ τᵀ D₂`,
  `D₁ = diag((∑_k N_k τ_kl)⁻¹)`, `D₂ = diag(N)`; `mixingMatrix_nonneg`: it has nonnegative entries
  when `τ` and `N` do.
* `commuterField_eq`: the field of infection by commuting is the network SIS field with the mixing
  matrix.
* `decay_of_vecMul_eq_smul`: for `A` with nonnegative entries, `β ≥ 0`, `γ ≥ 0`, a vector `v` with
  nonnegative entries and `vᵀ (β A - γ I) = r vᵀ` with `r ≤ -α`, every solution starting in
  `[0, 1]ⁿ` has `v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for `0 ≤ t₀ ≤ t`.
* `exists_decay_of_forall_re_le`: for an irreducible `A` on a nonempty index type, `β ≥ 0`, `γ ≥ 0`
  and `λ_max(β A - γ I) ≤ -α`, the left Perron eigenvector `v` of `β A - γ I` has positive entries
  and `v ⬝ x(t)` decays at rate `α` from every time `t₀ ≥ 0` along every solution starting in
  `[0, 1]ⁿ`.
* `exists_not_decay_of_lt_re`: for an irreducible `A` on a nonempty index type, `β ≥ 0`, `γ ≥ 0` and
  `λ_max(β A - γ I) > -α`, there is an initial state with entries in `(0, 1]`, from which a solution
  exists, such that along every solution from it no combination `v ⬝ x(t)` with `v` positive decays
  at rate `α`.
* `decay_rate_certificate_and_converse`: both parts at once, for `A` irreducible or a single
  location with `a ≥ 0`, on any finite index type, `β ≥ 0` and `γ ≥ 0`: if
  `λ_max(β A - γ I) ≤ -α`, the decay of the left Perron combination from every time `t₀ ≥ 0`, and
  if `λ_max(β A - γ I) > -α`, an initial state with entries in `(0, 1]` from which no positive
  combination decays at rate `α`.
* `covid_exists_decay_of_forall_re_le`: for the two-class model `IsCovidSolution` with an
  irreducible `A` on a nonempty index type, `β_a ≥ 0`, `β_s > 0`, `ε > 0`, nonnegative initial data,
  a time `t₀ ≥ 0` with every `s_i(t₀) > 0` and `λ_max(M(s(t₀))) ≤ -α` for the matrix `covidMatrix`,
  a positive combination of the infected fractions decays at rate `α` from `t₀`.

## Implementation

The decay statements apply `MetaMathlibExt.Matrix.dotProduct_le_exp_mul_of_vecMul_eq_smul`: on
`[0, 1]ⁿ` the SIS field is at most `(β A - γ I) x` entrywise, and the two-class field of the
infected classes is `M(s(t)) (xa, xs)`, which is at most `M(s(t₀)) (xa, xs)` entrywise once the
susceptible fractions have decreased. The Perron data of `A` give a left and a right eigenvector of
`β A - γ I`, and `MetaMathlibExt.Matrix.IsSupportIrreducible.re_le_of_mem_spectrum_smul_add`
identifies their eigenvalue with `λ_max(β A - γ I)`. For the converse, the initial state is a small
multiple `ε w` of the right Perron eigenvector `w` of `A`: there the derivative of
`v ⬝ x(t) - e^{-α t} (v ⬝ x(0))` at `t = 0` is positive. Solutions from `[0, 1]ⁿ` exist by
`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`. The two-class model keeps its fractions
nonnegative by `MetaMathlibExt.orthant_invariant_of_boundary_nonneg`, and the hypotheses `β_s > 0`
and `ε > 0`, with the irreducibility of `A` and `s(t₀) > 0`, make `M(s(t₀))` support-irreducible.

## References

* Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4
  (2022): main text Section 2, Eqs. (2.1)–(2.4); Supplementary Information, Sections 4.1–4.3,
  Eqs. (4.1)–(4.5), Propositions 4.1 and 4.2, Lemma 4.3. Published version: IEEE Transactions on
  Automatic Control 69 (2024) 4538–4553.
-/

@[expose] public section

open Real Set Matrix Filter
open scoped Topology Matrix
open MathlibExt.Biology.Ecology MetaMathlibExt.Matrix

namespace Domains.Biology.Epidemiology.NetworkSISDecayCertificate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The mixing matrix of a commuting population -/

/-- **Mobility mixing matrix.** For residents of location `i` who spend the fraction `τ i l` of
their time at location `l`, and populations `N j`, the mixing matrix has entries
`a_ij = ∑_l τ_il τ_jl N_j / ∑_k N_k τ_kl`. A location `l` with `∑_k N_k τ_kl = 0` contributes `0`
(division by zero is `0`).

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.3); Supplementary Information, Section 4.2,
Eq. (4.3). -/
noncomputable def mixingMatrix (τ : Matrix ι ι ℝ) (N : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ l, τ i l * τ j l * N j / ∑ k, N k * τ k l

/-- **Network SIS field from commuting.** With transmission rate `β`, recovery rate `γ`, time
fractions `τ` and populations `N`, location `i` has infected fraction `x i`; its susceptible
residents `(1 - x_i) τ_il` present at location `l` are infected at rate `β` times the prevalence
`∑_j N_j τ_jl x_j / ∑_k N_k τ_kl` among those present at `l`, and infected residents recover at rate
`γ`: `F_i(x) = ∑_l (1 - x_i) τ_il (∑_j N_j τ_jl x_j / ∑_k N_k τ_kl) β - γ x_i`. A location `l` with
`∑_k N_k τ_kl = 0` contributes `0` (division by zero is `0`).

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.2, Eq. (4.2). -/
noncomputable def commuterField (β γ : ℝ) (τ : Matrix ι ι ℝ) (N x : ι → ℝ) : ι → ℝ :=
  fun i => ∑ l, (1 - x i) * τ i l * ((∑ j, N j * τ j l * x j) / ∑ k, N k * τ k l) * β -
    γ * x i

omit [DecidableEq ι] in
/-- **The mixing matrix factors through the time fractions.** For time fractions `τ` and populations
`N`, the mixing matrix is `A = C Bᵀ` with `C = τ` and `Bᵀ = D₁ τᵀ D₂`, where
`D₁ = diag((∑_k N_k τ_kl)⁻¹)` (the inverse of `0` read as `0`) and `D₂ = diag(N)`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.4). -/
theorem mixingMatrix_eq_mul [DecidableEq ι] (τ : Matrix ι ι ℝ) (N : ι → ℝ) :
    mixingMatrix τ N =
      τ * (diagonal (fun l => (∑ k, N k * τ k l)⁻¹) * τᵀ * diagonal N) := by
  ext i j
  rw [mixingMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
/-- **The mixing matrix is nonnegative.** If every time fraction `τ i l` and every population `N j`
is nonnegative, then every entry of the mixing matrix is nonnegative.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.3). -/
theorem mixingMatrix_nonneg {τ : Matrix ι ι ℝ} {N : ι → ℝ} (hτ : ∀ i l, 0 ≤ τ i l)
    (hN : ∀ j, 0 ≤ N j) (i j : ι) : 0 ≤ mixingMatrix τ N i j :=
  Finset.sum_nonneg fun l _ => div_nonneg (mul_nonneg (mul_nonneg (hτ i l) (hτ j l)) (hN j))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hN k) (hτ k l))

omit [DecidableEq ι] in
/-- **Commuting gives the network SIS model.** For every transmission rate `β`, recovery rate `γ`,
time fractions `τ`, populations `N` and state `x`, the commuting field is the network SIS field
`(1 - x_i) ∑_j β a_ij x_j - γ x_i` with the mixing matrix `a = mixingMatrix τ N`, that is, the field
of `LevinsNetwork` with colonization matrix `β a` and extinction rates `γ`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.2, derivation of Eq. (4.3) from
Eq. (4.2). -/
theorem commuterField_eq (β γ : ℝ) (τ : Matrix ι ι ℝ) (N x : ι → ℝ) :
    commuterField β γ τ N x = LevinsNetwork.field (β • mixingMatrix τ N) (fun _ => γ) x := by
  funext i
  simp only [commuterField, LevinsNetwork.field, mulVec, dotProduct, Matrix.smul_apply,
    smul_eq_mul, mixingMatrix]
  congr 1
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ### Irreducible mixing matrices -/

omit [Fintype ι] [DecidableEq ι] in
-- An irreducible nonnegative matrix is support-irreducible.
private theorem isSupportIrreducible_of_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : IsSupportIrreducible A := by
  intro i j
  let := Matrix.toQuiver A
  obtain ⟨p, -⟩ := hA.connected i j
  induction p with
  | nil => exact .refl
  | @cons b c p e ih =>
    by_cases h : b = c
    · subst h
      exact ih
    · exact ih.tail ⟨h, e.down.ne'⟩

omit [Fintype ι] [DecidableEq ι] in
-- Every column of an irreducible matrix has a positive entry.
private theorem exists_pos_col_of_isIrreducible {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (j : ι) : ∃ k, 0 < A k j := by
  let := Matrix.toQuiver A
  obtain ⟨p, hp⟩ := hA.connected j j
  cases p with
  | nil => simp at hp
  | @cons b _ _ e => exact ⟨b, e.down⟩

/-! ### The decay-rate certificate for the network SIS model -/

/-- **Network SIS decay along a nonnegative left eigenvector.** Let `A` be a mixing matrix with
nonnegative entries on a finite index type, `β ≥ 0` a transmission rate and `γ ≥ 0` a recovery rate.
Let `v` have nonnegative entries with `vᵀ (β A - γ I) = r vᵀ`, and let `r ≤ -α`. Then every solution
`x` of the network SIS model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` on `[0, ∞)` (the system
`LevinsNetwork.IsSolution (β • A) (fun _ => γ)`) with `x(0) ∈ [0, 1]ⁿ` satisfies
`v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for all `0 ≤ t₀ ≤ t`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, proof of Proposition 4.1 for the
model (4.4). -/
theorem decay_of_vecMul_eq_smul {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {β γ α r : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hvW : v ᵥ* (β • A - γ • 1) = r • v) (hr : r ≤ -α) {x : ℝ → ι → ℝ}
    (hx : LevinsNetwork.IsSolution (β • A) (fun _ => γ) x) (hx0 : ∀ i, x 0 i ∈ Icc 0 1)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    v ⬝ᵥ x t ≤ exp (-(α * (t - t₀))) * v ⬝ᵥ x t₀ := by
  have hC : ∀ i j, 0 ≤ (β • A) i j := fun i j => mul_nonneg hβ (hA i j)
  have hbox : ∀ s, 0 ≤ s → ∀ i, x s i ∈ Icc 0 1 := fun s hs i =>
    hx.mem_Icc hC (fun _ => hγ) hx0 hs i
  refine MetaMathlibExt.Matrix.dotProduct_le_exp_mul_of_vecMul_eq_smul hv hvW hr
    (x' := fun s => LevinsNetwork.field (β • A) (fun _ => γ) (x s))
    (fun s hs => hx.hasDerivAt s (ht₀.trans hs)) (fun s hs i => (hbox s (ht₀.trans hs) i).1)
    (fun s hs => ?_) ht
  have hs : 0 ≤ s := ht₀.trans hs
  rw [LevinsNetwork.field_eq_sub_mulVec, dotProduct_sub, smul_one_eq_diagonal]
  have hq : 0 ≤ v ⬝ᵥ fun i => x s i * ((β • A) *ᵥ x s) i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (mul_nonneg (hbox s hs i).1
      (Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (hbox s hs j).1))
  linarith

omit [DecidableEq ι] in
/-- The network SIS model has a solution on `[0, ∞)` from every initial state in `[0, 1]ⁿ`. -/
private theorem exists_isSolution {C : Matrix ι ι ℝ} {e : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, 0 ≤ e i) {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Icc 0 1) :
    ∃ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution C e x ∧ x 0 = x₀ := by
  have hF : ContDiff ℝ 1 (LevinsNetwork.field C e) := by
    refine contDiff_pi.2 fun i => ?_
    simp only [LevinsNetwork.field, mulVec, dotProduct]
    fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : ι → ℝ) 1)) hF.locallyLipschitz.locallyLipschitzOn
  have hin : ∀ y ∈ Icc (0 : ι → ℝ) 1, ∀ i,
      (y i = (0 : ι → ℝ) i → 0 ≤ LevinsNetwork.field C e y i) ∧
        (y i = (1 : ι → ℝ) i → LevinsNetwork.field C e y i ≤ 0) := by
    intro y hy i
    constructor
    · intro hyi
      simp only [LevinsNetwork.field, hyi, Pi.zero_apply, sub_zero, one_mul, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (hy.1 j)
    · intro hyi
      simp only [LevinsNetwork.field, hyi, Pi.one_apply, sub_self, zero_mul, zero_sub, mul_one]
      exact neg_nonpos.2 (he i)
  obtain ⟨x, hx0, -, hx⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    (fun _ => zero_le_one) hK hin 0 (x₀ := x₀) ⟨fun i => (hx₀ i).1, fun i => (hx₀ i).2⟩
  exact ⟨x, ⟨fun t ht => hx t ht⟩, hx0⟩

/-- A function vanishing at `0` with positive derivative there is positive just after `0`. -/
private theorem exists_pos_of_hasDerivAt {g : ℝ → ℝ} {D : ℝ} (hg : HasDerivAt g D 0)
    (hD : 0 < D) (h0 : g 0 = 0) : ∃ t > 0, 0 < g t := by
  have h := hasDerivAt_iff_tendsto_slope.1 hg
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    (h.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).eventually (lt_mem_nhds hD)
  obtain ⟨t, hpos, ht⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨t, ht, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero] at hpos
  exact (div_pos_iff_of_pos_right ht).1 hpos

/-- **Decay-rate certificate for the network SIS model.** Let `A` be an irreducible mixing matrix on
a nonempty finite index type (its entries are nonnegative and every location reaches every location
along a path of positive length through positive entries), let `β ≥ 0` be the transmission rate and
`γ ≥ 0` the recovery rate, and suppose every complex eigenvalue `μ` of `β A - γ I` has `Re μ ≤ -α`,
that is, `λ_max(β A - γ I) ≤ -α`. Then there are a real `r` and a vector `v` with positive entries
such that `vᵀ (β A - γ I) = r vᵀ` and every complex eigenvalue `μ` of `β A - γ I` has `Re μ ≤ r`
(`v` is the left Perron eigenvector and `r = λ_max`), and every solution `x` of the network SIS
model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` on `[0, ∞)` with `x(0) ∈ [0, 1]ⁿ` satisfies
`v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for all `0 ≤ t₀ ≤ t`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.1 (first part) for
the model (4.4), with Lemma 4.3 for the Perron eigenvector. -/
theorem exists_decay_of_forall_re_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {β γ α : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hspec : ∀ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
      μ.re ≤ -α) :
    ∃ (r : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ v ᵥ* (β • A - γ • 1) = r • v ∧
      (∀ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
        μ.re ≤ r) ∧
      ∀ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x →
        (∀ i, x 0 i ∈ Icc 0 1) → ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
          v ⬝ᵥ x t ≤ exp (-(α * (t - t₀))) * v ⬝ᵥ x t₀ := by
  obtain ⟨ρ, u, w, hu, hw, hAw, huA⟩ :=
    (isSupportIrreducible_of_isIrreducible hA).exists_perron fun i j _ => hA.nonneg i j
  have hW : u ᵥ* (β • A - γ • 1) = (β * ρ - γ) • u := by
    rw [vecMul_sub, vecMul_smul, huA, vecMul_smul, vecMul_one, smul_smul, sub_smul]
  have hWw : (β • A - γ • 1) *ᵥ w = (β * ρ - γ) • w := by
    rw [sub_mulVec, smul_mulVec, hAw, smul_mulVec, one_mulVec, smul_smul, sub_smul]
  have hw0 : w ≠ 0 := fun h => (hw (Classical.arbitrary ι)).ne' (by simp [h])
  have hr : β * ρ - γ ≤ -α := by simpa using hspec _ (mem_spectrum_of_mulVec_eq_smul hw0 hWw)
  refine ⟨β * ρ - γ, u, hu, hW, fun μ hμ => ?_, fun x hx hx0 t₀ t ht₀ ht =>
    decay_of_vecMul_eq_smul (fun i j => hA.nonneg i j) hβ hγ
      (fun i => (hu i).le) hW hr hx hx0 ht₀ ht⟩
  have h := (isSupportIrreducible_of_isIrreducible hA).re_le_of_mem_spectrum_smul_add
    (fun i j _ => hA.nonneg i j) hu huA hβ (d := -γ) (by rwa [neg_smul, ← sub_eq_add_neg])
  linarith

/-- **Converse of the decay-rate certificate.** Let `A` be an irreducible mixing matrix on a
nonempty finite index type, let `β ≥ 0` be the transmission rate and `γ ≥ 0` the recovery rate, and
suppose some complex eigenvalue `μ` of `β A - γ I` has `Re μ > -α`, that is,
`λ_max(β A - γ I) > -α`. Then there is an initial state `x₀` with `0 < x₀ i ≤ 1` for every `i` such
that the network SIS model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` has a solution on `[0, ∞)`
starting at `x₀`, and for every such solution `x` and every vector `v` with positive entries there
is a time `t > 0` with `v ⬝ x(t) > e^{-α t} (v ⬝ x(0))`: no positive linear combination of the
`x_i(t)` decays at rate `α`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.1 (converse part)
for the model (4.4). -/
theorem exists_not_decay_of_lt_re [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {β γ α : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hspec : ∃ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
      -α < μ.re) :
    ∃ x₀ : ι → ℝ, (∀ i, 0 < x₀ i ∧ x₀ i ≤ 1) ∧
      (∃ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x → x 0 = x₀ →
        ∀ v : ι → ℝ, (∀ i, 0 < v i) → ∃ t > 0, exp (-(α * t)) * v ⬝ᵥ x 0 < v ⬝ᵥ x t := by
  obtain ⟨μ, hμ, hμα⟩ := hspec
  obtain ⟨ρ, u, w, hu, hw, hAw, huA⟩ :=
    (isSupportIrreducible_of_isIrreducible hA).exists_perron fun i j _ => hA.nonneg i j
  have hμρ := (isSupportIrreducible_of_isIrreducible hA).re_le_of_mem_spectrum_smul_add
    (fun i j _ => hA.nonneg i j) hu huA hβ (d := -γ) (by rwa [neg_smul, ← sub_eq_add_neg])
  set lam := β * ρ - γ with hlam_def
  have hlam : 0 < lam + α := by linarith
  set M := ∑ i, w i with hM_def
  have hM : 0 < M := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hwM : ∀ i, w i ≤ M := fun i =>
    Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ i)
  set K := |β * ρ| * M + 1 with hK_def
  have hK : 0 < K := by positivity
  set ε := min (1 / M) ((lam + α) / (2 * K)) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεM : ε * M ≤ 1 :=
    calc ε * M ≤ 1 / M * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
      _ = 1 := by field_simp
  have hεK : ε * K ≤ (lam + α) / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / M) ((lam + α) / (2 * K))) hK.le
    calc ε * K ≤ (lam + α) / (2 * K) * K := this
      _ = (lam + α) / 2 := by field_simp
  have hC : ∀ i j, 0 ≤ (β • A) i j := fun i j => mul_nonneg hβ (hA.nonneg i j)
  have hx₀ : ∀ i, 0 < (ε • w) i ∧ (ε • w) i ≤ 1 := fun i =>
    ⟨mul_pos hε (hw i), (mul_le_mul_of_nonneg_left (hwM i) hε.le).trans hεM⟩
  refine ⟨ε • w, hx₀, exists_isSolution hC (fun _ => hγ) fun i => ⟨(hx₀ i).1.le, (hx₀ i).2⟩,
    fun x hx hx0 v hv => ?_⟩
  have hfield : ∀ i, LevinsNetwork.field (β • A) (fun _ => γ) (ε • w) i =
      ε * w i * (lam - ε * (β * ρ) * w i) := by
    intro i
    have hAwi : (A *ᵥ w) i = ρ * w i := by rw [hAw]; rfl
    simp only [LevinsNetwork.field, smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul, hAwi,
      hlam_def]
    ring
  have hL : HasDerivAt (fun s => v ⬝ᵥ x s)
      (v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (x 0)) 0 := hx.hasDerivAt_sum v le_rfl
  have hE : HasDerivAt (fun t => exp (-(α * t)) * v ⬝ᵥ x 0) (-α * v ⬝ᵥ x 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul α).neg.exp).mul_const (v ⬝ᵥ x 0)
  have hD : 0 < v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (x 0) - -α * v ⬝ᵥ x 0 := by
    rw [hx0, neg_mul, sub_neg_eq_add]
    have : v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (ε • w) + α * v ⬝ᵥ (ε • w) =
        ∑ i, v i * (ε * w i) * (lam + α - ε * (β * ρ) * w i) := by
      simp only [dotProduct, hfield, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Finset.sum_pos (fun i _ => mul_pos (mul_pos (hv i) (mul_pos hε (hw i))) ?_)
      Finset.univ_nonempty
    have h1 : ε * (β * ρ) * w i ≤ ε * K := by
      calc ε * (β * ρ) * w i ≤ ε * (|β * ρ| * M) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right (le_abs_self _) (hw i).le).trans
                (mul_le_mul_of_nonneg_left (hwM i) (abs_nonneg _))) hε.le
        _ ≤ ε * K := mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  obtain ⟨t, ht, hpos⟩ := exists_pos_of_hasDerivAt (hL.sub hE) hD (by simp)
  exact ⟨t, ht, by simp only [Pi.sub_apply] at hpos; linarith⟩

/-- **Decay-rate certificate for the network SIS model and its converse.** Let `A` be a mixing
matrix on a finite index type of locations that is irreducible (its entries are nonnegative and
every location reaches every location along a path of positive length through positive entries)
or has a single location, with entry `a ≥ 0` (a single location is strongly connected under the
convention that a single vertex is, whatever its entry; there `β A - γ I` is the number
`β a - γ`). Let `β ≥ 0` be the transmission rate, `γ ≥ 0` the recovery rate and `α` a real
number. Write `λ_max(β A - γ I) ≤ -α` for "every complex eigenvalue `μ` of `β A - γ I` has
`Re μ ≤ -α`" and `λ_max(β A - γ I) > -α` for "some complex eigenvalue `μ` of `β A - γ I` has
`Re μ > -α`" (the Perron root `λ_max` of a matrix with nonnegative off-diagonal entries is the
largest real part of its eigenvalues). The solutions are those of the network SIS model
`x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` on `[0, ∞)`, and a combination `v ⬝ x(t)` decays at rate
`α` from time `t₀` when `v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for all `t ≥ t₀`.

1. If `λ_max(β A - γ I) ≤ -α`, there are a real `r` and a vector `v` with positive entries such
   that `vᵀ (β A - γ I) = r vᵀ` and every complex eigenvalue of `β A - γ I` has real part at most
   `r` (`v` is the left Perron eigenvector and `r = λ_max(β A - γ I)`), and along every solution
   `x` with `x(0) ∈ [0, 1]ⁿ`, `v ⬝ x(t)` decays at rate `α` from every time `t₀ ≥ 0`.
2. If `λ_max(β A - γ I) > -α`, there is an initial state `x₀` with `0 < x₀ i ≤ 1` for every `i`
   from which a solution exists, such that along every solution `x` from `x₀` and for every
   vector `v` with positive entries, `v ⬝ x(t)` does not decay at rate `α` from time `0`:
   `v ⬝ x(t) > e^{-α t} (v ⬝ x(0))` for some `t > 0`.

Neither `α ≥ 0` nor a nonempty set of locations is assumed: with no location, part 1 holds
trivially and part 2 is vacuous.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.1 (part 1: its
first part; part 2: its converse part) for the model (4.4), with Lemma 4.3 for the Perron
eigenvector. The source's Section 3 defines decay at rate `α` beginning at `t₀` by
"y(t) ≤ y(t0)e−αt for all t ≥ t0"; its proof of Proposition 4.1 bounds the derivative of
`v ⬝ x(t)` by `-α (v ⬝ x(t))`, which gives the factor `e^{-α (t - t₀)}` used here. For an
irreducible `A` the two parts are `exists_decay_of_forall_re_le` and `exists_not_decay_of_lt_re`;
the single location is proved here directly. -/
theorem decay_rate_certificate_and_converse {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible ∨ (Subsingleton ι ∧ ∀ i j, 0 ≤ A i j)) {β γ α : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) :
    ((∀ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
        μ.re ≤ -α) →
      ∃ (r : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ v ᵥ* (β • A - γ • 1) = r • v ∧
        (∀ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
          μ.re ≤ r) ∧
        ∀ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x →
          (∀ i, x 0 i ∈ Icc 0 1) → ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
            v ⬝ᵥ x t ≤ exp (-(α * (t - t₀))) * v ⬝ᵥ x t₀) ∧
    ((∃ μ ∈ spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)),
        -α < μ.re) →
      ∃ x₀ : ι → ℝ, (∀ i, 0 < x₀ i ∧ x₀ i ≤ 1) ∧
        (∃ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → ι → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => γ) x → x 0 = x₀ →
          ∀ v : ι → ℝ, (∀ i, 0 < v i) → ∃ t > 0, exp (-(α * t)) * v ⬝ᵥ x 0 < v ⬝ᵥ x t) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => ⟨0, 0, isEmptyElim, Subsingleton.elim _ _, by simp,
      fun x _ _ t₀ t _ _ => by simp [dotProduct]⟩, fun ⟨μ, hμ, _⟩ => by simp at hμ⟩
  rcases hA with hA | ⟨hsub, hA0⟩
  · exact ⟨exists_decay_of_forall_re_le hA hβ hγ, exists_not_decay_of_lt_re hA hβ hγ⟩
  obtain ⟨i₀⟩ := id hι
  have hall : ∀ i, i = i₀ := fun i => Subsingleton.elim i i₀
  have hsum : ∀ f : ι → ℝ, ∑ i, f i = f i₀ := fun f => Fintype.sum_subsingleton f i₀
  have hM : (β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix ι ι ℂ) ((β * A i₀ i₀ - γ : ℝ) : ℂ) := by
    ext i j
    rw [hall i, hall j]
    simp [Matrix.algebraMap_matrix_apply]
  have hsp : spectrum ℂ ((β • A - γ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) =
      {((β * A i₀ i₀ - γ : ℝ) : ℂ)} := by
    rw [hM]
    exact spectrum.scalar_eq _
  refine ⟨fun h => ?_, fun ⟨μ, hμ, hlt⟩ => ?_⟩
  · have hr : β * A i₀ i₀ - γ ≤ -α := by
      have h0 := h _ (by rw [hsp]; exact Set.mem_singleton _)
      rwa [Complex.ofReal_re] at h0
    have hW : (fun _ => (1 : ℝ)) ᵥ* (β • A - γ • 1) = (β * A i₀ i₀ - γ) • fun _ => (1 : ℝ) := by
      ext j
      rw [hall j]
      simp [Matrix.vecMul, dotProduct, hsum]
    refine ⟨β * A i₀ i₀ - γ, fun _ => 1, fun _ => one_pos, hW, fun μ hμ => ?_,
      fun x hx hx0 t₀ t ht₀ ht =>
        decay_of_vecMul_eq_smul hA0 hβ hγ (fun _ => zero_le_one) hW hr hx hx0 ht₀ ht⟩
    rw [hsp, Set.mem_singleton_iff] at hμ
    simp [hμ]
  · rw [hsp, Set.mem_singleton_iff] at hμ
    rw [hμ, Complex.ofReal_re] at hlt
    set D := β * A i₀ i₀ - γ + α with hD_def
    have hD : 0 < D := by linarith
    set K := β * A i₀ i₀ + 1 with hK_def
    have hβa : 0 ≤ β * A i₀ i₀ := mul_nonneg hβ (hA0 i₀ i₀)
    have hK : 0 < K := by linarith
    set ε := min 1 (D / (2 * K)) with hε_def
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεK : ε * (β * A i₀ i₀) ≤ D / 2 := by
      have h1 : ε * K ≤ D / 2 :=
        calc ε * K ≤ D / (2 * K) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
          _ = D / 2 := by field_simp
      have : ε * (β * A i₀ i₀) ≤ ε * K := mul_le_mul_of_nonneg_left (by linarith) hε.le
      linarith
    have hC : ∀ i j, 0 ≤ (β • A) i j := fun i j => mul_nonneg hβ (hA0 i j)
    refine ⟨fun _ => ε, fun _ => ⟨hε, hε1⟩,
      exists_isSolution hC (fun _ => hγ) fun _ => ⟨hε.le, hε1⟩, fun x hx hx0 v hv => ?_⟩
    have hfield : ∀ i, LevinsNetwork.field (β • A) (fun _ => γ) (fun _ => ε) i =
        ε * (β * A i₀ i₀ - γ - ε * (β * A i₀ i₀)) := by
      intro i
      rw [hall i]
      simp only [LevinsNetwork.field, Matrix.mulVec, dotProduct, hsum, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hL : HasDerivAt (fun s => v ⬝ᵥ x s)
        (v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (x 0)) 0 := hx.hasDerivAt_sum v le_rfl
    have hE : HasDerivAt (fun t => exp (-(α * t)) * v ⬝ᵥ x 0) (-α * v ⬝ᵥ x 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul α).neg.exp).mul_const (v ⬝ᵥ x 0)
    have key : v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (fun _ => ε) -
        -α * v ⬝ᵥ (fun _ => ε) = v i₀ * ε * (D - ε * (β * A i₀ i₀)) := by
      simp only [dotProduct, hfield, hsum, hD_def]
      ring
    have hDpos : 0 < v ⬝ᵥ LevinsNetwork.field (β • A) (fun _ => γ) (x 0) - -α * v ⬝ᵥ x 0 := by
      rw [hx0, key]
      exact mul_pos (mul_pos (hv i₀) hε) (by linarith)
    obtain ⟨t, ht, hpos⟩ := exists_pos_of_hasDerivAt (hL.sub hE) hDpos (by simp)
    exact ⟨t, ht, by simp only [Pi.sub_apply] at hpos; linarith⟩

/-! ### The two-class COVID-19 network model -/

omit [DecidableEq ι] in
/-- **Two-class network COVID-19 model.** On locations `ι` with mixing matrix `A`, `s t i`, `xa t i`
and `xs t i` are the susceptible, asymptomatic infected and symptomatic infected fractions at
location `i`. With transmission rates `β_a`, `β_s`, symptom-onset rate `ε` and recovery rates `r_a`,
`r_s`, the triple solves on `[0, ∞)` (two-sided derivatives at every `t ≥ 0`)
`s_i' = -s_i ∑_j a_ij (β_a xa_j + β_s xs_j)`,
`xa_i' = s_i ∑_j a_ij (β_a xa_j + β_s xs_j) - (ε + r_a) xa_i` and `xs_i' = ε xa_i - r_s xs_i`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.1); Supplementary Information, Section 4.3,
Eq. (4.5). -/
structure IsCovidSolution (A : Matrix ι ι ℝ) (βa βs ε ra rs : ℝ) (s xa xs : ℝ → ι → ℝ) :
    Prop where
  /-- Susceptibles are infected at rate `s_i ∑_j a_ij (β_a xa_j + β_s xs_j)`. -/
  hasDerivAt_s : ∀ t, 0 ≤ t →
    HasDerivAt s (fun i => -(s t i * (A *ᵥ (βa • xa t + βs • xs t)) i)) t
  /-- New infections enter the asymptomatic class, which loses `(ε + r_a) xa_i`. -/
  hasDerivAt_xa : ∀ t, 0 ≤ t →
    HasDerivAt xa (fun i => s t i * (A *ᵥ (βa • xa t + βs • xs t)) i - (ε + ra) * xa t i) t
  /-- Symptoms appear at rate `ε` and symptomatic infected recover at rate `r_s`. -/
  hasDerivAt_xs : ∀ t, 0 ≤ t → HasDerivAt xs (fun i => ε * xa t i - rs * xs t i) t

/-- **Linear part of the two-class model.** For a mixing matrix `A`, transmission rates `β_a`,
`β_s`, symptom-onset rate `ε`, recovery rates `r_a`, `r_s` and susceptible fractions `σ`, the matrix
`M(σ)` on `ι ⊕ ι` (asymptomatic block first, then symptomatic) is
`M(σ) = [[β_a diag(σ) A - (ε + r_a) I, β_s diag(σ) A], [ε I, -r_s I]]`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.2) (the bottom right block `M(t)` at
`s(t) = σ`); Supplementary Information, Section 4.3, Eq. (4.5). -/
def covidMatrix (A : Matrix ι ι ℝ) (βa βs ε ra rs : ℝ) (σ : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (βa • (diagonal σ * A) - (ε + ra) • 1) (βs • (diagonal σ * A)) (ε • 1) (-(rs • 1))

/-- **The infected classes evolve by `M(s)`.** For every state, `M(σ)` applied to the stacked
infected fractions `(xa, xs)` gives `σ_i ∑_j a_ij (β_a xa_j + β_s xs_j) - (ε + r_a) xa_i` on the
asymptomatic block and `ε xa_i - r_s xs_i` on the symptomatic block, the right-hand sides of the
two-class model with `s = σ`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), main text Section 2, Eqs. (2.1) and (2.2). -/
theorem covidMatrix_mulVec (A : Matrix ι ι ℝ) (βa βs ε ra rs : ℝ) (σ xa xs : ι → ℝ) :
    covidMatrix A βa βs ε ra rs σ *ᵥ Sum.elim xa xs =
      Sum.elim (fun i => σ i * (A *ᵥ (βa • xa + βs • xs)) i - (ε + ra) * xa i)
        (fun i => ε * xa i - rs * xs i) := by
  ext k
  rcases k with i | i
  · simp only [covidMatrix, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, sub_mulVec,
      smul_mulVec, ← mulVec_mulVec, mulVec_diagonal, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_add, mulVec_smul, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  · simp only [covidMatrix, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, smul_mulVec,
      one_mulVec, neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    ring

omit [DecidableEq ι] in
/-- Solutions of the two-class model with nonnegative initial data stay nonnegative. -/
private theorem IsCovidSolution.nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {βa βs ε ra rs : ℝ} (hβa : 0 ≤ βa) (hβs : 0 ≤ βs) (hε : 0 ≤ ε) {s xa xs : ℝ → ι → ℝ}
    (hsol : IsCovidSolution A βa βs ε ra rs s xa xs)
    (h0 : ∀ i, 0 ≤ s 0 i ∧ 0 ≤ xa 0 i ∧ 0 ≤ xs 0 i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ s t i ∧ 0 ≤ xa t i ∧ 0 ≤ xs t i := by
  let G : (ι ⊕ (ι ⊕ ι) → ℝ) → ι ⊕ (ι ⊕ ι) → ℝ := fun z =>
    Sum.elim
      (fun i => -(z (.inl i) * ∑ j, A i j * (βa * z (.inr (.inl j)) + βs * z (.inr (.inr j)))))
      (Sum.elim
        (fun i => z (.inl i) * ∑ j, A i j * (βa * z (.inr (.inl j)) + βs * z (.inr (.inr j))) -
          (ε + ra) * z (.inr (.inl i)))
        (fun i => ε * z (.inr (.inl i)) - rs * z (.inr (.inr i))))
  have hG : ContDiff ℝ 1 G := by
    refine contDiff_pi.2 fun k => ?_
    rcases k with i | i | i <;> simp only [G, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  let y : ℝ → ι ⊕ (ι ⊕ ι) → ℝ := fun t => Sum.elim (s t) (Sum.elim (xa t) (xs t))
  have hy : ∀ t ∈ Ici (0 : ℝ), HasDerivAt y (G (y t)) t := by
    intro t ht
    refine hasDerivAt_pi.2 fun k => ?_
    rcases k with i | i | i
    · refine (hasDerivAt_pi.1 (hsol.hasDerivAt_s t ht) i).congr_deriv ?_
      simp [G, y, mulVec, dotProduct]
    · refine (hasDerivAt_pi.1 (hsol.hasDerivAt_xa t ht) i).congr_deriv ?_
      simp [G, y, mulVec, dotProduct]
    · refine (hasDerivAt_pi.1 (hsol.hasDerivAt_xs t ht) i).congr_deriv ?_
      simp [G, y]
  have hbd : ∀ z : ι ⊕ (ι ⊕ ι) → ℝ, (∀ k, 0 ≤ z k) → ∀ k, z k = 0 → 0 ≤ G z k := by
    intro z hz k hk
    have hsum : ∀ i, 0 ≤ ∑ j, A i j * (βa * z (.inr (.inl j)) + βs * z (.inr (.inr j))) :=
      fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j)
        (add_nonneg (mul_nonneg hβa (hz _)) (mul_nonneg hβs (hz _)))
    rcases k with i | i | i
    · simp only [G, Sum.elim_inl] at hk ⊢
      rw [hk, zero_mul, neg_zero]
    · simp only [G, Sum.elim_inr, Sum.elim_inl] at hk ⊢
      rw [hk, mul_zero, sub_zero]
      exact mul_nonneg (hz _) (hsum i)
    · simp only [G, Sum.elim_inr] at hk ⊢
      rw [hk, mul_zero, sub_zero]
      exact mul_nonneg hε (hz _)
  have hy0 : ∀ k, 0 ≤ y 0 k := by
    intro k
    rcases k with i | i | i
    exacts [(h0 i).1, (h0 i).2.1, (h0 i).2.2]
  have h := MetaMathlibExt.orthant_invariant_of_boundary_nonneg hG.locallyLipschitz hbd
    (convex_Ici 0) hy self_mem_Ici hy0 t ht ht
  exact ⟨h (.inl i), h (.inr (.inl i)), h (.inr (.inr i))⟩

omit [DecidableEq ι] in
/-- Susceptible fractions do not increase along a nonnegative solution. -/
private theorem IsCovidSolution.s_le {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {βa βs ε ra rs : ℝ} (hβa : 0 ≤ βa) (hβs : 0 ≤ βs) (hε : 0 ≤ ε) {s xa xs : ℝ → ι → ℝ}
    (hsol : IsCovidSolution A βa βs ε ra rs s xa xs)
    (h0 : ∀ i, 0 ≤ s 0 i ∧ 0 ≤ xa 0 i ∧ 0 ≤ xs 0 i) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (i : ι) : s t i ≤ s t₀ i := by
  have hanti : AntitoneOn (fun t => s t i) (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -(s t i * (A *ᵥ (βa • xa t + βs • xs t)) i)) (convex_Ici t₀)
      (fun t ht => (hasDerivAt_pi.1 (hsol.hasDerivAt_s t (ht₀.trans ht)) i).continuousAt
        |>.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_) <;> rw [interior_Ici] at ht
    · exact (hasDerivAt_pi.1 (hsol.hasDerivAt_s t (ht₀.trans ht.le)) i).hasDerivWithinAt
    · have hn := fun j => hsol.nonneg hA hβa hβs hε h0 (ht₀.trans ht.le) j
      refine neg_nonpos.2 (mul_nonneg (hn i).1 (Finset.sum_nonneg fun j _ => ?_))
      exact mul_nonneg (hA i j) (add_nonneg (mul_nonneg hβa (hn j).2.1)
        (mul_nonneg hβs (hn j).2.2))
  exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- For nonnegative susceptibles, `M(σ)` has nonnegative off-diagonal entries. -/
private theorem covidMatrix_offDiag_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {βa βs ε ra rs : ℝ} (hβa : 0 ≤ βa) (hβs : 0 ≤ βs) (hε : 0 ≤ ε) {σ : ι → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) :
    ∀ k l, k ≠ l → 0 ≤ covidMatrix A βa βs ε ra rs σ k l := by
  intro k l hkl
  rcases k with i | i <;> rcases l with j | j
  · have hij : i ≠ j := fun h => hkl (by rw [h])
    simpa [covidMatrix, diagonal_mul, hij] using mul_nonneg hβa (mul_nonneg (hσ i) (hA i j))
  · simpa [covidMatrix, diagonal_mul] using mul_nonneg hβs (mul_nonneg (hσ i) (hA i j))
  · simp only [covidMatrix, fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp [hε]
  · have hij : i ≠ j := fun h => hkl (by rw [h])
    simp [covidMatrix, hij]

/-- With `β_s > 0`, `ε > 0` and positive susceptibles, `M(σ)` is support-irreducible when `A` is
irreducible. -/
private theorem covidMatrix_isSupportIrreducible {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {βa βs ε ra rs : ℝ} (hβs : 0 < βs) (hε : 0 < ε) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsSupportIrreducible (covidMatrix A βa βs ε ra rs σ) := by
  set M := covidMatrix A βa βs ε ra rs σ
  have hback : ∀ j, M (.inr j) (.inl j) ≠ 0 := fun j => by simp [M, covidMatrix, hε.ne']
  have hcross : ∀ k j, A k j ≠ 0 → M (.inl k) (.inr j) ≠ 0 := fun k j h => by
    simp [M, covidMatrix, diagonal_mul, hβs.ne', (hσ k).ne', h]
  have hlift : ∀ i j, Relation.ReflTransGen (fun k l => k ≠ l ∧ M k l ≠ 0) (.inl i) (.inl j) := by
    intro i j
    induction (isSupportIrreducible_of_isIrreducible hA) i j with
    | refl => exact .refl
    | @tail k l _ hkl ih =>
      exact (ih.tail ⟨Sum.inl_ne_inr, hcross k l hkl.2⟩).tail ⟨Sum.inr_ne_inl, hback l⟩
  intro p q
  have hstart : ∃ i, Relation.ReflTransGen (fun k l => k ≠ l ∧ M k l ≠ 0) p (.inl i) := by
    rcases p with i | i
    · exact ⟨i, .refl⟩
    · exact ⟨i, .single ⟨Sum.inr_ne_inl, hback i⟩⟩
  obtain ⟨i, hi⟩ := hstart
  rcases q with j | j
  · exact hi.trans (hlift i j)
  · obtain ⟨k, hk⟩ := exists_pos_col_of_isIrreducible hA j
    exact (hi.trans (hlift i k)).tail ⟨Sum.inl_ne_inr, hcross k j hk.ne'⟩

/-- **Decay-rate certificate for the two-class COVID-19 network model.** Let `A` be an irreducible
mixing matrix on a nonempty finite index type, let `β_a ≥ 0`, `β_s > 0` be the transmission rates
and `ε > 0` the symptom-onset rate (the recovery rates `r_a`, `r_s` are arbitrary reals), and let
`(s, xa, xs)` solve the two-class network model on `[0, ∞)` with nonnegative initial data. Let
`t₀ ≥ 0` be a time at which every susceptible fraction `s_i(t₀)` is positive, and suppose every
complex eigenvalue `μ` of `M(s(t₀))` has `Re μ ≤ -α`, that is, `λ_max(M(s(t₀))) ≤ -α`. Then there
are a real `r` and a vector `v` on `ι ⊕ ι` with positive entries such that `vᵀ M(s(t₀)) = r vᵀ` and
every complex eigenvalue `μ` of `M(s(t₀))` has `Re μ ≤ r`, and the positive combination
`v ⬝ (xa(t), xs(t))` of the infected fractions satisfies
`v ⬝ (xa(t), xs(t)) ≤ e^{-α (t - t₀)} (v ⬝ (xa(t₀), xs(t₀)))` for every `t ≥ t₀`.

Source: Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control",
arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.2 for the model
(4.5) (main text (2.1)–(2.2)). -/
theorem covid_exists_decay_of_forall_re_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {βa βs ε ra rs α : ℝ} (hβa : 0 ≤ βa) (hβs : 0 < βs) (hε : 0 < ε)
    {s xa xs : ℝ → ι → ℝ} (hsol : IsCovidSolution A βa βs ε ra rs s xa xs)
    (h0 : ∀ i, 0 ≤ s 0 i ∧ 0 ≤ xa 0 i ∧ 0 ≤ xs 0 i) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hs : ∀ i, 0 < s t₀ i)
    (hspec : ∀ μ ∈ spectrum ℂ ((covidMatrix A βa βs ε ra rs (s t₀)).map (algebraMap ℝ ℂ)),
      μ.re ≤ -α) :
    ∃ (r : ℝ) (v : ι ⊕ ι → ℝ), (∀ k, 0 < v k) ∧
      v ᵥ* covidMatrix A βa βs ε ra rs (s t₀) = r • v ∧
      (∀ μ ∈ spectrum ℂ ((covidMatrix A βa βs ε ra rs (s t₀)).map (algebraMap ℝ ℂ)),
        μ.re ≤ r) ∧
      ∀ t, t₀ ≤ t → v ⬝ᵥ Sum.elim (xa t) (xs t) ≤
        exp (-(α * (t - t₀))) * v ⬝ᵥ Sum.elim (xa t₀) (xs t₀) := by
  have hι : Nonempty (ι ⊕ ι) := ⟨.inl (Classical.arbitrary ι)⟩
  have hMetz := covidMatrix_offDiag_nonneg (ra := ra) (rs := rs) hA.nonneg hβa hβs.le hε.le
    fun i => (hs i).le
  have hirr := covidMatrix_isSupportIrreducible (βa := βa) (ra := ra) (rs := rs) hA hβs hε hs
  obtain ⟨r, v, w, hv, hw, hMw, hvM⟩ := hirr.exists_perron hMetz
  have hw0 : w ≠ 0 := fun h => (hw (Classical.arbitrary _)).ne' (by simp [h])
  have hr : r ≤ -α := by simpa using hspec _ (mem_spectrum_of_mulVec_eq_smul hw0 hMw)
  refine ⟨r, v, hv, hvM, fun μ hμ => hirr.re_le_of_mem_spectrum hMetz hv hvM hμ,
    fun t ht => MetaMathlibExt.Matrix.dotProduct_le_exp_mul_of_vecMul_eq_smul
      (fun k => (hv k).le) hvM hr (x := fun t => Sum.elim (xa t) (xs t))
      (x' := fun t => covidMatrix A βa βs ε ra rs (s t) *ᵥ Sum.elim (xa t) (xs t))
      (fun t ht => ?_) (fun t ht k => ?_) (fun t ht => ?_) ht⟩
  · rw [covidMatrix_mulVec]
    refine hasDerivAt_pi.2 fun k => ?_
    rcases k with i | i
    · simpa using hasDerivAt_pi.1 (hsol.hasDerivAt_xa t (ht₀.trans ht)) i
    · simpa using hasDerivAt_pi.1 (hsol.hasDerivAt_xs t (ht₀.trans ht)) i
  · have hn := hsol.nonneg hA.nonneg hβa hβs.le hε.le h0 (ht₀.trans ht)
    rcases k with i | i
    exacts [(hn i).2.1, (hn i).2.2]
  · rw [covidMatrix_mulVec, covidMatrix_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
    have hn := fun j => hsol.nonneg hA.nonneg hβa hβs.le hε.le h0 (ht₀.trans ht) j
    have hforce : 0 ≤ (A *ᵥ (βa • xa t + βs • xs t)) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hA.nonneg i j)
        (add_nonneg (mul_nonneg hβa (hn j).2.1) (mul_nonneg hβs.le (hn j).2.2))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right
      (hsol.s_le hA.nonneg hβa hβs.le hε.le h0 ht₀ ht i) hforce) _) (hv _).le

end Domains.Biology.Epidemiology.NetworkSISDecayCertificate
