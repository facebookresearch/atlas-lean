/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Order.Compact

/-!
# The nonlinear decomposition principle for dynamic compartmental systems

A compartmental system with `n` compartments exchanges material through nonnegative flows
`f_{ij}(t, x) = q_{ij}(t, x) x_j` from `j` to `i`, with an external input `z_i(t, x)` into
compartment `i` and an output `y_j(t, x) = q_{0j}(t, x) x_j` out of compartment `j`, so that
`ẋ_i = z_i + ∑_j f_{ij} - y_i - ∑_j f_{ji}`. The **decomposition** splits every storage
`x_i = ∑_k (x_{i_k} + x̲_{i_k})` into the part `x_{i_k}` that entered through compartment `k` from
outside and the part `x̲_{i_k}` derived from the initial stock of compartment `k`; the flows are
split in proportion to the storages, `f_{i_k j_k} = x_{j_k} q_{ij}(t, x)`, and the subsystem `k`
receives the external input `z_k` only at compartment `k`. This yields a closed nonlinear system
for the `2 n²` decomposed storages, coupled through the total storage `x`.

## Main definitions and results

* `CompartmentalSystem`: the data and the regularity hypotheses of the source (Section 2.1).
* `IsSolution`, `IsDecomposedSolution`: the original and the decomposed system, with the external
  input `z_k` scaled by `α_k` and the initial stock of compartment `k` by `β_k` (the reduced data of
  the decomposition principle; the source takes `α_k, β_k ∈ {0, 1}`, the arguments here hold for any
  real `α_k`, `β_k`).
* `total_isSolution` (**nonlinear decomposition principle**, Theorem 5 of the preprint): the sum of
  the substorages of a solution of the decomposed system with data `α`, `β` solves the original
  system with the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x_{k,0} e_k`.
* `substorage_eq_zero_of_no_input`, `initialSubstorage_eq_zero_of_no_stock`: the subsystems without
  input, respectively without initial stock, vanish identically; `decomposition_principle` is
  Theorem 5 for `α_k, β_k ∈ {0, 1}`: `x = ∑_k (α_k x_k + β_k x̲_k)` solves the original system with
  the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x_{k,0} e_k`.
* `det_initialSubstorage_ne_zero` (Theorem 4, item 3, for the initial substorage matrix): if every
  initial stock `x_{k,0} ≠ 0`, the matrix `X̲(t)` of the columns `x̲_k(t)` is invertible at every
  time of the interval.

Local existence and uniqueness for the decomposed and the original systems (Theorem 3 and Theorem 4,
items 1 and 2) are in `WantedExt`.

## Modelling choices

* The preprint writes the flows with `q_{ij}` continuous in `(t, x)` and continuously differentiable
  in `x` (equation (4)); `IsRegular` takes this to mean that `q` is continuous in `(t, x)`, that
  `q(t, ·)` is differentiable and that its derivative is continuous in `(t, x)` jointly (the
  standard hypothesis for local Lipschitz continuity in `x`, locally uniformly in `t`).
  Nonnegativity of the flows is part of the definition of a compartmental system (Definition 1 of
  the preprint); conservation (7) is not needed for the results stated here and is not part of the
  structure.
* The exterior is not a compartment: the output intensity `q_{0j}` and the input `z_i` are separate
  functions (`f_{0j} = q_{0j} x_j`, `f_{i0} = z_i`), and the flow `f_{ii}` of a compartment into
  itself, which cancels in the balance, is allowed as in the source.
* The decomposed system is written in the equivalent linear form
  `Ẏ_k = α_k z_k(t, x) e_k + A(t, x) Y_k`, `Ẇ_k = A(t, x) W_k` with the flow-intensity matrix
  `A(t, x)` (`flowMatrix`: `A_{ij} = q_{ij}` for `i ≠ j`, `A_{ii} = q_{ii} - q_{0i} - ∑_l q_{li}`)
  evaluated at the total storage `x = ∑_k (Y_k + W_k)`; this is the system of subflows
  `f_{i_k j_k} = x_{j_k} q_{ij}(t, x)` of the source (equations (27) and (44)).
* A domain `I` for the time and `Ω` for the storages are open, `I` an interval and `Ω` connected,
  as in the source; the initial time lies in `I`.

## References

* H. Coskun, *Nonlinear decomposition principle and fundamental matrix solutions for dynamic
  compartmental systems*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 6553-6605,
  <https://doi.org/10.3934/dcdsb.2019155>; read as the arXiv copy 1811.11885 (latest version,
  updated September 2019), Section 2 (Definition 1, equations (4)-(10), (14)-(15), (24)-(27),
  (44), (66)-(70), Proposition 2, Theorems 3-5), whose numbering the docstrings use; the published
  numbering (Section 2.1, condition (2.4), Definition 2.1, ...) differs.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

open Matrix Set Finset

/-- The storage vector `x = (x_1, …, x_n)` of `n` compartments. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- A function `g(t, x)` is **regular** on `I × Ω` if it is continuous in `(t, x)`, differentiable
in `x` and its derivative in `x` is continuous in `(t, x)`. -/
def IsRegular {n : ℕ} (I : Set ℝ) (Ω : Set (State n)) (g : ℝ → State n → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × State n => g p.1 p.2) (I ×ˢ Ω) ∧
    (∀ t ∈ I, DifferentiableOn ℝ (g t) Ω) ∧
    ContinuousOn (fun p : ℝ × State n => fderiv ℝ (g p.1) p.2) (I ×ˢ Ω)

/-- A **compartmental system** (Definition 1 of the preprint, without conservation) on the time
interval `I` and the domain `Ω` of storages: the flow from compartment `j` to `i` is
`f_{ij}(t, x) = q i j t x * x j`, the output of compartment `j` is `q0 j t x * x j` and the external
input into compartment `i` is `z i t x`; all are nonnegative and `q`, `q0`, `z` are regular. -/
structure CompartmentalSystem (n : ℕ) where
  /-- The time interval. -/
  I : Set ℝ
  /-- The domain of the storages. -/
  Ω : Set (State n)
  /-- The flow intensity per unit storage from compartment `j` to compartment `i`. -/
  q : Fin n → Fin n → ℝ → State n → ℝ
  /-- The output intensity per unit storage of compartment `j`. -/
  q0 : Fin n → ℝ → State n → ℝ
  /-- The external input into compartment `i`. -/
  z : Fin n → ℝ → State n → ℝ
  isOpen_I : IsOpen I
  ordConnected_I : I.OrdConnected
  isOpen_Ω : IsOpen Ω
  isPreconnected_Ω : IsPreconnected Ω
  q_regular : ∀ i j, IsRegular I Ω (q i j)
  q0_regular : ∀ i, IsRegular I Ω (q0 i)
  z_regular : ∀ i, IsRegular I Ω (z i)
  q_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i j, 0 ≤ q i j t x * x j
  q0_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ j, 0 ≤ q0 j t x * x j
  z_nonneg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i, 0 ≤ z i t x

variable {n : ℕ} (S : CompartmentalSystem n)

/-- The **flow-intensity matrix** `A(t, x)`: `A x` is the net flow `∑_j f_{ij} - y_i - ∑_j f_{ji}`
of the system at the storage `x`, with `A_{ij} = q_{ij}` for `i ≠ j` and
`A_{ii} = q_{ii} - q_{0i} - ∑_l q_{li}`. -/
noncomputable def flowMatrix (t : ℝ) (x : State n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => S.q i j t x - if i = j then S.q0 i t x + ∑ l, S.q l i t x else 0

/-- The vector field of the system with the external inputs `α_i z_i` scaled by `α`:
`ẋ_i = α_i z_i(t, x) + ∑_j f_{ij} - y_i - ∑_j f_{ji}`. -/
noncomputable def vfield (α : Fin n → ℝ) (t : ℝ) (x : State n) : State n :=
  (fun i => α i * S.z i t x) + flowMatrix S t x *ᵥ x

/-- `x` is a **solution** on `J` of the system with inputs scaled by `α` and initial condition
`x t₀ = x₀`: `J ⊆ I` contains `t₀`, `x t ∈ Ω` and `ẋ = vfield α t x` on `J`. -/
def IsSolution (α : Fin n → ℝ) (t₀ : ℝ) (x₀ : State n) (J : Set ℝ) (x : ℝ → State n) : Prop :=
  J ⊆ S.I ∧ t₀ ∈ J ∧ x t₀ = x₀ ∧
    ∀ t ∈ J, x t ∈ S.Ω ∧ HasDerivAt x (vfield S α t (x t)) t

/-- The total storage `x = ∑_k (x_k + x̲_k)` of the substorages `Y k = x_k` (derived from the
external input into compartment `k`) and the initial substorages `W k = x̲_k` (derived from the
initial stock of compartment `k`). -/
def total (Y W : Fin n → ℝ → State n) (t : ℝ) : State n := ∑ k, (Y k t + W k t)

/-- `(Y, W)` is a **solution of the decomposed system** on `J` with the input `α_k z_k` into
compartment `k` and the initial stock `β_k x₀_k` of compartment `k` (equations (44) and (66) of the
preprint): `Y k t₀ = 0`, `W k t₀ = β_k x₀_k e_k`, and
`Ẏ_k = α_k z_k(t, x) e_k + A(t, x) Y_k`, `Ẇ_k = A(t, x) W_k` for the total storage
`x = ∑_k (Y_k + W_k)` in `Ω`. -/
def IsDecomposedSolution (α β : Fin n → ℝ) (t₀ : ℝ) (x₀ : State n) (J : Set ℝ)
    (Y W : Fin n → ℝ → State n) : Prop :=
  J ⊆ S.I ∧ t₀ ∈ J ∧ (∀ k, Y k t₀ = 0) ∧ (∀ k, W k t₀ = Pi.single k (β k * x₀ k)) ∧
    ∀ t ∈ J, total Y W t ∈ S.Ω ∧ ∀ k,
      HasDerivAt (Y k)
        (Pi.single k (α k * S.z k t (total Y W t)) + flowMatrix S t (total Y W t) *ᵥ Y k t) t ∧
      HasDerivAt (W k) (flowMatrix S t (total Y W t) *ᵥ W k t) t

variable {S}

/-- A matrix applied to the total storage is the sum of its values on the substorages. -/
theorem mulVec_total (A : Matrix (Fin n) (Fin n) ℝ) (Y W : Fin n → ℝ → State n) (t : ℝ) :
    A *ᵥ total Y W t = ∑ k, A *ᵥ Y k t + ∑ k, A *ᵥ W k t := by
  unfold total
  rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_add _ _ _

/-- **The nonlinear decomposition principle** (Theorem 5 of the preprint, derived here from the
decomposed system): the total storage of a solution of the decomposed system with the input `α_k
z_k` and the initial stock `β_k x₀_k` is a solution of the original system with the input
`∑_k α_k z_k e_k` and the initial condition `∑_k β_k x₀_k e_k`. For `α_k, β_k ∈ {0, 1}`, as in the
source, this is the superposition of the subsystems that are switched on.

Source: Coskun (2019), Theorem 5 and Theorem 4 (2). -/
theorem total_isSolution {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J : Set ℝ}
    {Y W : Fin n → ℝ → State n} (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    IsSolution S α t₀ (fun i => β i * x₀ i) J (total Y W) := by
  obtain ⟨hJ, ht0, hY0, hW0, hder⟩ := h
  refine ⟨hJ, ht0, ?_, fun t ht => ⟨(hder t ht).1, ?_⟩⟩
  · ext i
    simp [total, hY0, hW0, Finset.sum_apply, Pi.single_apply]
  · have h1 : HasDerivAt (total Y W)
        (∑ k, ((Pi.single k (α k * S.z k t (total Y W t)) +
            flowMatrix S t (total Y W t) *ᵥ Y k t) +
          flowMatrix S t (total Y W t) *ᵥ W k t)) t := by
      exact HasDerivAt.fun_sum fun k _ => ((hder t ht).2 k).1.add ((hder t ht).2 k).2
    refine h1.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    simp only [vfield]
    rw [Finset.sum_add_distrib, Finset.univ_sum_single (fun i => α i * S.z i t (total Y W t)),
      mulVec_total]
    abel

/-! ### Uniqueness for the linear systems of the subsystems -/

/-- The sum of the absolute values of the entries of a matrix, which bounds its operator norm. -/
def entrySum (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |A i j|

theorem entrySum_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem entrySum_neg (A : Matrix (Fin n) (Fin n) ℝ) : entrySum (-A) = entrySum A := by
  simp [entrySum]

/-- The sum of the absolute values of the entries bounds the operator norm of a matrix. -/
theorem norm_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (v : State n) :
    ‖A *ᵥ v‖ ≤ entrySum A * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg A) (norm_nonneg _))).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = |∑ j, A i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ entrySum A * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg _)

/-- **Forward uniqueness for a linear system**: if `ḟ = A(t) f` on an interval `J` with continuous
coefficients and `f t₁ = 0` at some `t₁ ≥` the time `t` considered, then `f` vanishes on `[t₁, t]`.
-/
theorem eq_zero_of_linear_ode_forward {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → State n}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn (fun t => entrySum (A t)) J)
    (hf : ∀ t ∈ J, HasDerivAt f (A t *ᵥ f t) t) {t₁ t : ℝ} (ht₁ : t₁ ∈ J) (ht : t ∈ J)
    (hle : t₁ ≤ t) (h₁ : f t₁ = 0) : f t = 0 := by
  have hsub : Icc t₁ t ⊆ J := hJ.out ht₁ ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun s => A s *ᵥ f s) (K := C)
    (a := t₁) (b := t) (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) h₁
    (fun s hs => ?_) t ⟨hle, le_rfl⟩
  have hs' : s ∈ Icc t₁ t := Ico_subset_Icc_self hs
  calc ‖A s *ᵥ f s‖ ≤ entrySum (A s) * ‖f s‖ := norm_mulVec_le _ _
    _ ≤ C * ‖f s‖ := mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self _) (by simpa [abs_of_nonneg (entrySum_nonneg _)] using hC s hs'))
        (norm_nonneg _)

/-- **Uniqueness for a linear system with continuous coefficients** (Grönwall): if `ḟ = A(t) f` on
an interval `J` with `t ↦ ‖A t‖` continuous and `f t₁ = 0` at some `t₁ ∈ J`, then `f = 0` on `J`. -/
theorem eq_zero_of_linear_ode {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → State n}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn (fun t => entrySum (A t)) J)
    (hf : ∀ t ∈ J, HasDerivAt f (A t *ᵥ f t) t) {t₁ : ℝ} (ht₁ : t₁ ∈ J) (h₁ : f t₁ = 0) :
    ∀ t ∈ J, f t = 0 := by
  intro t ht
  rcases le_total t₁ t with hle | hle
  · exact eq_zero_of_linear_ode_forward hJ hA hf ht₁ ht hle h₁
  · -- reverse time
    have hJ' : (Neg.neg ⁻¹' J : Set ℝ).OrdConnected := by
      refine ⟨fun x hx y hy z hz => ?_⟩
      exact hJ.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hA' : ContinuousOn (fun s => entrySum (-A (-s))) (Neg.neg ⁻¹' J) := by
      simp only [entrySum_neg]
      exact hA.comp continuous_neg.continuousOn (fun s hs => hs)
    have hf' : ∀ s ∈ (Neg.neg ⁻¹' J : Set ℝ), HasDerivAt (fun r => f (-r))
        ((-A (-s)) *ᵥ f (-s)) s := by
      intro s hs
      have h := (hf (-s) hs).scomp s (hasDerivAt_neg s)
      refine (h : HasDerivAt (fun r => f (-r)) ((-1 : ℝ) • (A (-s) *ᵥ f (-s))) s).congr_deriv ?_
      simp [Matrix.neg_mulVec]
    have := eq_zero_of_linear_ode_forward hJ' hA' hf' (t₁ := -t₁) (t := -t)
      (by simpa using ht₁) (by simpa using ht) (by linarith) (by simpa using h₁)
    simpa using this

/-! ### The subsystems without input or initial stock, and the initial substorage matrix -/

section Subsystems

variable {α β : Fin n → ℝ} {t₀ : ℝ} {x₀ : State n} {J : Set ℝ} {Y W : Fin n → ℝ → State n}

/-- The total storage of a solution of the decomposed system is continuous. -/
theorem continuousOn_total (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    ContinuousOn (total Y W) J := fun t ht =>
  ((total_isSolution h).2.2.2 t ht).2.continuousAt.continuousWithinAt

/-- The flow-intensity matrix along a solution of the decomposed system has continuous entries. -/
theorem continuousOn_entrySum_flowMatrix (h : IsDecomposedSolution S α β t₀ x₀ J Y W) :
    ContinuousOn (fun t => entrySum (flowMatrix S t (total Y W t))) J := by
  have hmaps : MapsTo (fun t => (t, total Y W t)) J (S.I ×ˢ S.Ω) := fun t ht =>
    ⟨h.1 ht, (h.2.2.2.2 t ht).1⟩
  have hcomp : ContinuousOn (fun t => (t, total Y W t)) J :=
    continuousOn_id.prodMk (continuousOn_total h)
  have hq : ∀ i j, ContinuousOn (fun t => S.q i j t (total Y W t)) J := fun i j =>
    (S.q_regular i j).1.comp hcomp hmaps
  have hq0 : ∀ i, ContinuousOn (fun t => S.q0 i t (total Y W t)) J := fun i =>
    (S.q0_regular i).1.comp hcomp hmaps
  unfold entrySum flowMatrix
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  simp only [Matrix.of_apply]
  refine ContinuousOn.abs ?_
  by_cases hij : i = j
  · subst hij
    have := (hq i i).fun_sub
      ((hq0 i).fun_add (continuousOn_finsetSum Finset.univ fun l _ => hq l i))
    simpa using this
  · simpa [hij] using hq i j

/-- **A subsystem without external input vanishes**: if `α_k = 0`, then `x_k ≡ 0` on the interval
(the proof of Theorem 5 of the preprint; the subsystem is a linear system with zero initial value).
-/
theorem substorage_eq_zero_of_no_input (h : IsDecomposedSolution S α β t₀ x₀ J Y W)
    (hJ : J.OrdConnected) {k : Fin n} (hk : α k = 0) : ∀ t ∈ J, Y k t = 0 :=
  eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h)
    (fun t ht => by simpa [hk] using ((h.2.2.2.2 t ht).2 k).1) h.2.1 (h.2.2.1 k)

/-- **An initial subsystem without initial stock vanishes**: if `β_k = 0`, then `x̲_k ≡ 0` on the
interval (the proof of Theorem 5 of the preprint). -/
theorem initialSubstorage_eq_zero_of_no_stock (h : IsDecomposedSolution S α β t₀ x₀ J Y W)
    (hJ : J.OrdConnected) {k : Fin n} (hk : β k = 0) : ∀ t ∈ J, W k t = 0 :=
  eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h)
    (fun t ht => ((h.2.2.2.2 t ht).2 k).2) h.2.1 (by simp [h.2.2.2.1 k, hk])

/-- **The nonlinear decomposition principle with the sources switched on or off** (Theorem 5 of the
preprint): for `α_k, β_k ∈ {0, 1}` and a solution of the decomposed system with the input `α_k z_k`
and the initial stock `β_k x₀_k`, the storage `x = ∑_k (α_k x_k + β_k x̲_k)` solves the original
system with the inputs `∑_k α_k z_k e_k` and the initial condition `∑_k β_k x₀_k e_k`. -/
theorem decomposition_principle (h : IsDecomposedSolution S α β t₀ x₀ J Y W) (hJ : IsOpen J)
    (hJ' : J.OrdConnected) (hα : ∀ k, α k = 0 ∨ α k = 1) (hβ : ∀ k, β k = 0 ∨ β k = 1) :
    IsSolution S α t₀ (fun i => β i * x₀ i) J (fun t => ∑ k, (α k • Y k t + β k • W k t)) := by
  have heq : ∀ t ∈ J, ∑ k, (α k • Y k t + β k • W k t) = total Y W t := by
    intro t ht
    refine Finset.sum_congr rfl fun k _ => ?_
    have hY : α k • Y k t = Y k t := by
      rcases hα k with h0 | h1
      · rw [h0, zero_smul, substorage_eq_zero_of_no_input h hJ' h0 t ht]
      · rw [h1, one_smul]
    have hW : β k • W k t = W k t := by
      rcases hβ k with h0 | h1
      · rw [h0, zero_smul, initialSubstorage_eq_zero_of_no_stock h hJ' h0 t ht]
      · rw [h1, one_smul]
    rw [hY, hW]
  obtain ⟨hJI, ht0, hx0, hder⟩ := total_isSolution h
  refine ⟨hJI, ht0, ?_, fun t ht => ?_⟩
  · change ∑ k, (α k • Y k t₀ + β k • W k t₀) = _
    rw [heq t₀ ht0]
    exact hx0
  · have hev : (fun t => ∑ k, (α k • Y k t + β k • W k t)) =ᶠ[nhds t] total Y W :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) heq
    change ∑ k, (α k • Y k t + β k • W k t) ∈ S.Ω ∧ HasDerivAt _
      (vfield S α t (∑ k, (α k • Y k t + β k • W k t))) t
    rw [heq t ht]
    exact ⟨(hder t ht).1, ((hder t ht).2).congr_of_eventuallyEq hev⟩

/-- **The initial substorage matrix is invertible** (Theorem 4, item 3 of the preprint, for `X̲`):
if every initial stock `x₀_k` is nonzero, the columns `x̲_k(t)` of the initial substorage matrix
`X̲(t) = (x̲_{i_k}(t))` are linearly independent at every time `t` of the interval of a solution of
the decomposed system with the full data (`β = 1`). -/
theorem det_initialSubstorage_ne_zero (h : IsDecomposedSolution S α 1 t₀ x₀ J Y W)
    (hJ : J.OrdConnected) (hx : ∀ k, x₀ k ≠ 0) {t : ℝ} (ht : t ∈ J) :
    (Matrix.of fun i k => W k t i).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hmc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set f : ℝ → State n := fun s => ∑ k, c k • W k s with hf
  have hder : ∀ s ∈ J, HasDerivAt f (flowMatrix S s (total Y W s) *ᵥ f s) s := by
    intro s hs
    have h1 : HasDerivAt f (∑ k, c k • (flowMatrix S s (total Y W s) *ᵥ W k s)) s :=
      HasDerivAt.fun_sum fun k _ => (((h.2.2.2.2 s hs).2 k).2).const_smul (c k)
    refine h1.congr_deriv ?_
    simp [hf, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have h0 : f t = 0 := by
    ext i
    have := congrFun hmc i
    simpa [hf, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using this
  have hz := eq_zero_of_linear_ode hJ (continuousOn_entrySum_flowMatrix h) hder ht h0 t₀ h.2.1
  apply hc
  ext k
  have := congrFun hz k
  simp only [hf, h.2.2.2.1, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    Pi.one_apply, one_mul] at this
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact (mul_eq_zero.1 this).resolve_right (hx k)

end Subsystems

end Domains.Biology.Dynamics.NonlinearDecompositionPrinciple
