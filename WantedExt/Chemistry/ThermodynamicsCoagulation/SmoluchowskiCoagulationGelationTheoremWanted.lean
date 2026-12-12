/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The Smoluchowski coagulation gelation theorem for homogeneous kernels -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set

/-- The first moment (mass) `M₁ = ∑_{k ≥ 1} k c_k` of a sequence of cluster concentrations. -/
noncomputable def coagulationMass (c : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * c k

/-- `c : [0, ∞) → ℝ^ℕ` is a weak solution of the discrete Smoluchowski coagulation equation
`dc_k/dt = (1/2) ∑_{i+j=k} K(i, j) c_i c_j - c_k ∑_{j ≥ 1} K(k, j) c_j` (`k ≥ 1`) on `[0, ∞)`:
each `c_k` is continuous and nonnegative (the index `0` is unused, `c₀ = 0`), the mass is finite
and `M₁(t) ≤ M₁(0)`, `∑_j K(k, j) c_j ∈ L¹_loc` for every `k`, and the equations hold in
integrated form. -/
def IsSmoluchowskiWeakSolution (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, ContinuousOn (fun t => c t k) (Ici 0)) ∧
  (∀ t, 0 ≤ t → c t 0 = 0 ∧ ∀ k, 0 ≤ c t k) ∧
  (∀ t, 0 ≤ t → Summable (fun k : ℕ => (k : ℝ) * c t k) ∧
    coagulationMass (c t) ≤ coagulationMass (c 0)) ∧
  (∀ k, 1 ≤ k → ∀ T, 0 ≤ T → IntegrableOn (fun t => ∑' j, K k j * c t j) (Icc 0 T)) ∧
  ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → c t k = c 0 k + ∫ s in (0 : ℝ)..t,
    ((1 / 2) * ∑ i ∈ Finset.Ioo 0 k, K i (k - i) * c s i * c s (k - i) -
      c s k * ∑' j, K k j * c s j)

/-- A coagulation kernel: symmetric and nonnegative on `ℕ_{≥1}²`. -/
def IsCoagulationKernel (K : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, K i j = K j i) ∧ ∀ i j, 0 ≤ K i j

/-- An initial datum of finite positive-cone mass: `c₀ = 0` at index `0`, `c_k ≥ 0`, and
`M₁ = ∑ k c_k < ∞`. -/
def IsCoagulationInitialDatum (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ (∀ k, 0 ≤ c k) ∧ Summable (fun k : ℕ => (k : ℝ) * c k)

/-- **Smoluchowski gelation (discrete equation).** Let `c > 0`, `λ ∈ (1, 2]` and let `c(0)` be an
initial datum with `0 < M₁(0) < ∞`. Then there is a time `T`, depending only on `c`, `λ` and the
initial datum, such that for every symmetric kernel with
`c (i j)^{λ/2} ≤ K(i, j) ≤ C i j` (any `C > 0`) and every weak solution with this initial datum,
`M₁(t) < M₁(0)` for some `t ≤ T`; that is, the gelation time
`T_gel = inf {t ≥ 0 | M₁(t) < M₁(0)}` is at most `T < ∞`.

For the product kernel `K(i, j) = i j` (`λ = 2`), `dM₂/dt = M₂²` while mass is conserved, so the
second moment blows up at `t = 1 / M₂(0)`; for monodisperse data `c_k(0) = δ_{k1}` this gives
`T_gel = 1`.

Sources: M. Escobedo, S. Mischler and B. Perthame, *Gelation in coagulation and fragmentation
models*, Communications in Mathematical Physics 231 (2002), no. 1, 157–188,
https://doi.org/10.1007/s00220-002-0680-9; I. Jeon, *Existence of gelling solutions for
coagulation-fragmentation equations*, Communications in Mathematical Physics 194 (1998), no. 3,
541–567, https://doi.org/10.1007/s002200050368; J. B. McLeod, *On an infinite set of non-linear
differential equations*, The Quarterly Journal of Mathematics 13 (1962), no. 1, 119–128,
https://doi.org/10.1093/qmath/13.1.119. -/
public theorem_wanted smoluchowski_discrete_gelation (cK lam : ℝ) (hcK : 0 < cK)
    (hlam₁ : 1 < lam) (hlam₂ : lam ≤ 2) (c₀ : ℕ → ℝ) (hc₀ : IsCoagulationInitialDatum c₀)
    (hmass : 0 < coagulationMass c₀) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (K : ℕ → ℕ → ℝ) (C : ℝ), 0 < C → IsCoagulationKernel K →
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
        cK * ((i : ℝ) * j) ^ (lam / 2) ≤ K i j ∧ K i j ≤ C * i * j) →
      ∀ c : ℝ → ℕ → ℝ, IsSmoluchowskiWeakSolution K c → c 0 = c₀ →
        ∃ t, 0 ≤ t ∧ t ≤ T ∧ coagulationMass (c t) < coagulationMass c₀

/-- **Smoluchowski mass conservation (discrete equation).** If `K` is a symmetric nonnegative
kernel with `K(i, j) ≤ C (i + j)` for all `i, j ≥ 1`, then for every initial datum with
`M₁(0) < ∞` there is a weak solution with `M₁(t) = M₁(0)` for all `t ≥ 0`, so `T_gel = ∞`.
Homogeneous kernels of degree `λ ≤ 1` such as `i^λ + j^λ` or `(i j)^{λ/2}` satisfy this bound.

Sources: J. M. Ball and J. Carr, *The discrete coagulation-fragmentation equations: existence,
uniqueness, and density conservation*, Journal of Statistical Physics 61 (1990), 203–234,
https://doi.org/10.1007/bf01013961; M. Escobedo, S. Mischler and B. Perthame, *Gelation in
coagulation and fragmentation models*, Communications in Mathematical Physics 231 (2002), no. 1,
157–188, https://doi.org/10.1007/s00220-002-0680-9. -/
public theorem_wanted smoluchowski_discrete_mass_conservation (K : ℕ → ℕ → ℝ) (C : ℝ)
    (hK : IsCoagulationKernel K) (hC : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → K i j ≤ C * (i + j))
    (c₀ : ℕ → ℝ) (hc₀ : IsCoagulationInitialDatum c₀) :
    ∃ c : ℝ → ℕ → ℝ, IsSmoluchowskiWeakSolution K c ∧ c 0 = c₀ ∧
      ∀ t, 0 ≤ t → coagulationMass (c t) = coagulationMass c₀

/-- The mass `M₁(f) = ∫_0^∞ x f(x) dx` of a size density on `(0, ∞)`. -/
noncomputable def continuousCoagulationMass (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, x * f x

/-- `f : [0, ∞) × (0, ∞) → [0, ∞)` is a weak solution of the continuous Smoluchowski equation
`∂_t f(t, x) = (1/2) ∫_0^x K(x - y, y) f(t, x - y) f(t, y) dy - f(t, x) ∫_0^∞ K(x, y) f(t, y) dy`:
for `t ≥ 0`, `f(t, ·) ≥ 0` is integrable against `(1 + x) dx` on `(0, ∞)` with
`M₁(t) ≤ M₁(0)`; the coagulation integrand is locally integrable in time for sizes in compact
subsets of `(0, ∞)`; and for every compactly supported continuous test function `φ` on `(0, ∞)`
the weak form holds:
`∫ φ f(t) = ∫ φ f(0) + ∫_0^t (1/2) ∫∫ K(x, y) f(s, x) f(s, y) (φ(x + y) - φ(x) - φ(y)) dx dy ds`. -/
def IsContinuousSmoluchowskiWeakSolution (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → (∀ x, 0 < x → 0 ≤ f t x) ∧ IntegrableOn (fun x => (1 + x) * f t x) (Ioi 0) ∧
    continuousCoagulationMass (f t) ≤ continuousCoagulationMass (f 0)) ∧
  (∀ T a b : ℝ, 0 ≤ T → 0 < a →
    IntegrableOn (fun p : ℝ × ℝ × ℝ => K p.2.1 p.2.2 * f p.1 p.2.1 * f p.1 p.2.2)
      (Icc 0 T ×ˢ (Icc a b ×ˢ Ioi 0))) ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → ∀ t, 0 ≤ t →
    ∫ x in Ioi 0, φ x * f t x = ∫ x in Ioi 0, φ x * f 0 x + ∫ s in (0 : ℝ)..t,
      (1 / 2) * ∫ x in Ioi 0, ∫ y in Ioi 0,
        K x y * f s x * f s y * (φ (x + y) - φ x - φ y)

/-- **Smoluchowski gelation and mass conservation (continuous equation).** The dichotomy of
`smoluchowski_discrete_gelation` and `smoluchowski_discrete_mass_conservation` holds for the
continuous coagulation equation on `x > 0`, with `M₁(t) = ∫_0^∞ x f(t, x) dx`, for measurable
symmetric nonnegative kernels on `(0, ∞)²`:

1. if `c (x y)^{λ/2} ≤ K(x, y) ≤ C x y` with `c > 0`, `λ ∈ (1, 2]`, then for every initial size
   density `f₀ ≥ 0` with `∫ (1 + x) f₀ < ∞` and `M₁(0) > 0` there is `T`, depending only on `c`,
   `λ` and `f₀`, such that every weak solution with `f(0) = f₀` has `M₁(t) < M₁(0)` for some
   `t ≤ T`;
2. if `K(x, y) ≤ C (x + y)`, then for every such initial density there is a weak solution with
   `M₁(t) = M₁(0)` for all `t ≥ 0`.

The integrability of `f₀` against `(1 + x) dx` is the continuous counterpart of a finite-mass
initial sequence, which has finitely many clusters per unit volume automatically.

Sources: M. Escobedo, S. Mischler and B. Perthame, *Gelation in coagulation and fragmentation
models*, Communications in Mathematical Physics 231 (2002), no. 1, 157–188,
https://doi.org/10.1007/s00220-002-0680-9; I. Jeon, *Existence of gelling solutions for
coagulation-fragmentation equations*, Communications in Mathematical Physics 194 (1998), no. 3,
541–567, https://doi.org/10.1007/s002200050368. -/
public theorem_wanted smoluchowski_continuous_dichotomy (f₀ : ℝ → ℝ)
    (hf₀ : ∀ x, 0 < x → 0 ≤ f₀ x) (hf₀i : IntegrableOn (fun x => (1 + x) * f₀ x) (Ioi 0)) :
    (∀ cK lam : ℝ, 0 < cK → 1 < lam → lam ≤ 2 → 0 < continuousCoagulationMass f₀ →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ (K : ℝ → ℝ → ℝ) (C : ℝ), Measurable (fun p : ℝ × ℝ => K p.1 p.2) →
        (∀ x y, K x y = K y x) → (∀ x y, 0 ≤ K x y) → 0 < C →
        (∀ x y, 0 < x → 0 < y → cK * (x * y) ^ (lam / 2) ≤ K x y ∧ K x y ≤ C * x * y) →
        ∀ f : ℝ → ℝ → ℝ, IsContinuousSmoluchowskiWeakSolution K f → f 0 = f₀ →
          ∃ t, 0 ≤ t ∧ t ≤ T ∧ continuousCoagulationMass (f t) < continuousCoagulationMass f₀) ∧
    ∀ (K : ℝ → ℝ → ℝ) (C : ℝ), Measurable (fun p : ℝ × ℝ => K p.1 p.2) →
      (∀ x y, K x y = K y x) → (∀ x y, 0 ≤ K x y) →
      (∀ x y, 0 < x → 0 < y → K x y ≤ C * (x + y)) →
      ∃ f : ℝ → ℝ → ℝ, IsContinuousSmoluchowskiWeakSolution K f ∧ f 0 = f₀ ∧
        ∀ t, 0 ≤ t → continuousCoagulationMass (f t) = continuousCoagulationMass f₀

end WantedExt.Chemistry.ThermodynamicsCoagulation
