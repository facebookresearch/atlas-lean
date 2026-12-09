/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.PolynomialModelRecoveryWanted

open scoped BigOperators
open Filter

/-- Evaluation at the observed points. -/
def evaluationMap (K A : Type*) [Field K] {m : ℕ} (X : Fin m → A) :
    (A → K) →ₗ[K] (Fin m → K) where
  toFun f i := f (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The span of the chosen basis vectors. -/
noncomputable def selectedSpan {K A ι : Type*} [Field K]
    (b : Module.Basis ι K (A → K)) (S : Finset ι) : Submodule K (A → K) :=
  Submodule.span K (b '' (S : Set ι))

/-- Optimality: every selection of `m` basis vectors complements the evaluation kernel.
This is the direct-sum formulation of general position. -/
def IsOptimal {K A ι : Type*} [Field K] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) : Prop :=
  ∀ S : Finset ι, S.card = m →
    IsCompl (selectedSpan b S) (evaluationMap K A X).ker

/-- The interpolant in the selected span, obtained by projecting along the evaluation kernel. -/
noncomputable def interpolant {K A ι : Type*} [Field K] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (S : {S : Finset ι // S.card = m}) (f : A → K) : A → K :=
  ((selectedSpan b S.val).projectionOnto (evaluationMap K A X).ker
    (hopt S.val S.property) f : A → K)

/-- Probability of actual recovery under the uniform law on the finite space of `m`-element
basis selections: the cardinality of the recovery event divided by that of the sample space.
The theorem below ensures that this space is nonempty. -/
noncomputable def recoveryProbability {K A ι : Type*} [Field K] [Fintype ι] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (f : A → K) : ℝ := by
  classical
  exact (Fintype.card {S : {S : Finset ι // S.card = m} //
    interpolant b X hopt S f = f} : ℝ) /
    (Fintype.card {S : Finset ι // S.card = m} : ℝ)

/-- For natural numbers `d`, `m`, `t`, the recovery rate is
`C(d - t, d - m) / C(d, m)` if `t ≤ m`, and `0` otherwise.
Subtraction is truncated at `0`; the real quotient is `0` when `C(d, m) = 0`.
With `d = q^n`, this is Delgado-Eckert's (2009) formula, Theorem 17. -/
noncomputable def recoveryRate (d m t : ℕ) : ℝ :=
  if t ≤ m then ((d - t).choose (d - m) : ℝ) / (d.choose m : ℝ) else 0

/-- **Probability of recovering a polynomial model from optimal finite-field data.**
For a finite field `K` with `q` elements and `n` variables, `b` is the fundamental monomial
basis indexed by exponents below `q`. The `m < q^n` distinct observations are optimal when
every `m`-element monomial selection complements the evaluation kernel. For a nonzero
function `f` with exactly `t` nonzero coefficients in `b`, projection onto a uniformly
chosen monomial span recovers `f` exactly when that selection contains its coefficient
support. The probability is `C(q^n - t, q^n - m) / C(q^n, m)` for `t ≤ m`, and zero otherwise.
For `t ≤ m` it equals the product of `(m - j)/(q^n - j)` over `j < t`, bounded by
`(m/q^n)^t`; for one term it equals `m/q^n`.

For fixed positive `t`, the rate tends to `r^t` along any sequence of integer sample sizes
`M k ≤ q^k` whose observed fractions tend to `r`. This makes precise the fixed-fraction
limit, without requiring `r*q^k` to be integral. For fixed `m` it tends to zero.
The limits concern the same combinatorial rate identified with the recovery probability;
they apply whenever optimal data with those sample sizes exist. The finite-field hypothesis
ensures `q > 1`. The complement formulation uses an algebraic bilinear form, rather than a
positive-definite real or complex inner product.

The source states the fixed-fraction approximation for `r = m/q^n` with `0 < r < 1`,
as `C(d - t, d - rd) / C(d, rd) ≈ r^t` for large `d` (journal Remark 19;
preprint Remark 21). The source does not prove the bound `(m/q^n)^t`, the value
`m/q^n` for one term, or the limit along sequences of sample sizes.

Sources: Edgar Delgado-Eckert, "Reverse Engineering Time Discrete Finite Dynamical Systems:
A Feasible Undertaking?", PLoS ONE 4 (2009), e4939,
https://doi.org/10.1371/journal.pone.0004939; preprint (2007), Section 3,
https://doi.org/10.48550/arXiv.0706.3234. -/
theorem_wanted probability_recovering_polynomial_model
    (K : Type*) [Field K] [Fintype K] (n m t : ℕ)
    (b : Module.Basis (Fin n → Fin (Fintype.card K)) K ((Fin n → K) → K))
    (hb : ∀ (α : Fin n → Fin (Fintype.card K)) (x : Fin n → K),
      b α x = ∏ i : Fin n, x i ^ (α i).val)
    (X : Fin m → (Fin n → K)) (hX : Function.Injective X)
    (hm : m < Fintype.card K ^ n) (hopt : IsOptimal b X)
    (f : (Fin n → K) → K) (hf : f ≠ 0) (ht : (b.repr f).support.card = t) :
    let q := Fintype.card K
    let d := q ^ n
    let P := recoveryProbability b X hopt f
    1 < q ∧
    Module.finrank K ((Fin n → K) → K) = d ∧
    Function.Surjective (evaluationMap K (Fin n → K) X) ∧
    Module.finrank K (evaluationMap K (Fin n → K) X).ker = d - m ∧
    0 < t ∧
    Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} = d.choose m ∧
    0 < Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} ∧
    (∀ S : {S : Finset (Fin n → Fin q) // S.card = m},
      interpolant b X hopt S f ∈ selectedSpan b S.val ∧
      evaluationMap K (Fin n → K) X (interpolant b X hopt S f) =
        evaluationMap K (Fin n → K) X f ∧
      (∀ g : (Fin n → K) → K, g ∈ selectedSpan b S.val →
        evaluationMap K (Fin n → K) X g = evaluationMap K (Fin n → K) X f →
        g = interpolant b X hopt S f) ∧
      (interpolant b X hopt S f = f ↔ (b.repr f).support ⊆ S.val) ∧
      (interpolant b X hopt S f = f → t ≤ m)) ∧
    0 ≤ P ∧ P ≤ 1 ∧
    P = recoveryRate d m t ∧
    (t ≤ m → P = ((d - t).choose (d - m) : ℝ) / (d.choose m : ℝ)) ∧
    (m < t → P = 0) ∧
    (t ≤ m →
      P = ∏ j ∈ Finset.range t, ((m - j : ℕ) : ℝ) / ((d - j : ℕ) : ℝ)) ∧
    (t ≤ m → P ≤ ((m : ℝ) / (d : ℝ)) ^ t) ∧
    (t = 1 → P = (m : ℝ) / (d : ℝ)) ∧
    (∀ (M : ℕ → ℕ) (r : ℝ), (∀ k, M k ≤ q ^ k) →
      Tendsto (fun k => (M k : ℝ) / (q ^ k : ℝ)) atTop (nhds r) →
      Tendsto (fun k => recoveryRate (q ^ k) (M k) t) atTop (nhds (r ^ t))) ∧
    Tendsto (fun k => recoveryRate (q ^ k) m t) atTop (nhds 0)

end WantedExt.Biology.PolynomialModelRecoveryWanted
