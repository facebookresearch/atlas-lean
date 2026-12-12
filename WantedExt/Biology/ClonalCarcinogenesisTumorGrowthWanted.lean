/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Clonal carcinogenesis and tumor growth

Formal target statements for two theorems of mathematical oncology:

1. **Moolgavkar–Venzon–Knudson two-stage clonal expansion hazard (1979, 1981, 1988).** `X`
   normal stem cells produce initiated cells as a Poisson process of rate `ν₁ X`. Each initiated
   cell divides into two initiated cells at rate `α`, dies or differentiates at rate `β`, and
   divides into one initiated and one malignant cell at rate `μ`. The probability `P t` that a
   single initiated cell has produced no malignant cell by time `t` solves the Kolmogorov
   backward Riccati equation `P' = α P ^ 2 + β - (α + β + μ) P` with `P 0 = 1`, the probability
   of no malignant cell by age `t` is `S t = exp (-ν₁ X ∫₀ᵗ (1 - P s) ds)`, and the cancer hazard
   `h = -S' / S` has the exact closed form
   `h t = ν₁ X μ (exp ((B - A) t) - 1) / (B exp ((B - A) t) - A)`, where `A < 0 < B` are the
   roots of `z ^ 2 + (α - β - μ) z - α μ = 0`, that is
   `A, B = (-(α - β - μ) ∓ √((α - β - μ) ^ 2 + 4 α μ)) / 2`. Equivalently `-A / α` and `-B / α`
   are the roots of `α z ^ 2 + (β - α + μ) z - μ = 0`. The hazard starts at `0` with slope
   `ν₁ X μ` and increases to the plateau `ν₁ X μ / B`, unlike the unbounded Armitage–Doll power
   law.
2. **Perthame–Quirós–Vázquez Hele–Shaw limit (2014).** The cell density `n_m ≥ 0` of a solid
   tumor on `ℝ^d` moves by Darcy's law with pressure `p_m = m / (m - 1) n_m ^ (m - 1)` and
   proliferates at a pressure-limited rate `G(p)` that decreases and vanishes at the homeostatic
   pressure `pH > 0`: `∂t n_m - div (n_m ∇p_m) = n_m G(p_m)`. As the stiffness exponent
   `m → ∞`, `n_m` and `p_m` converge strongly in `L¹((0, T) × ℝ^d)` to a solution
   `(n∞, p∞)` of a Hele–Shaw free-boundary problem in weak form: `0 ≤ n∞ ≤ 1`, `n∞ = 1` where
   `p∞ > 0`, `∂t n∞ = Δ p∞ + n∞ G(p∞)` in distributions, and the complementarity relation
   `p∞ (Δ p∞ + G(p∞)) = 0` holds in its integrated form. Formally `p∞` solves `-Δ p∞ = G(p∞)`
   in the tumor `Ω(t) = {p∞(t) > 0}` with `p∞ = 0` on `∂Ω(t)`, and `∂Ω(t)` moves with normal
   speed `|∇p∞|`; Perthame, Quirós and Vázquez show that this geometric law is only formal and
   fails where the tumor meets regions with `n∞ < 1`, so the weak formulation is the rigorous
   content stated here.

Sources:
- S. H. Moolgavkar and D. J. Venzon, *Two-event models for carcinogenesis: incidence curves for
  childhood and adult tumors*, Math. Biosci. 47 (1979), 55–77.
- S. H. Moolgavkar and A. G. Knudson, *Mutation and cancer: a model for human carcinogenesis*,
  J. Natl. Cancer Inst. 66 (1981), 1037–1052.
- S. H. Moolgavkar, A. Dewanji and D. J. Venzon, *A stochastic two-stage model for cancer risk
  assessment. I. The hazard function and the probability of tumor*, Risk Anal. 8 (1988),
  383–392.
- B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical models of
  tumor growth*, Arch. Ration. Mech. Anal. 212 (2014), 93–127; arXiv:1301.2612, Section 2.
-/

@[expose] public section

open Filter Topology MeasureTheory Laplacian
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

namespace WantedExt.Biology.ClonalCarcinogenesisTumorGrowthWanted

/-! ## Moolgavkar–Venzon–Knudson two-stage clonal expansion -/

/-- The negative root `A = (-(α - β - μ) - √((α - β - μ) ^ 2 + 4 * α * μ)) / 2` of
`z ^ 2 + (α - β - μ) * z - α * μ = 0` for the two-stage clonal expansion model with initiated
cell division rate `α`, death or differentiation rate `β` and malignant transformation rate `μ`
(Moolgavkar, Dewanji and Venzon 1988). -/
noncomputable def mvkRootA (α β μ : ℝ) : ℝ :=
  (-(α - β - μ) - Real.sqrt ((α - β - μ) ^ 2 + 4 * α * μ)) / 2

/-- The positive root `B = (-(α - β - μ) + √((α - β - μ) ^ 2 + 4 * α * μ)) / 2` of
`z ^ 2 + (α - β - μ) * z - α * μ = 0` for the two-stage clonal expansion model with initiated
cell division rate `α`, death or differentiation rate `β` and malignant transformation rate `μ`
(Moolgavkar, Dewanji and Venzon 1988). -/
noncomputable def mvkRootB (α β μ : ℝ) : ℝ :=
  (-(α - β - μ) + Real.sqrt ((α - β - μ) ^ 2 + 4 * α * μ)) / 2

/-- The exact cancer hazard of the two-stage clonal expansion model at age `t`:
`ν₁ * X * μ * (exp ((B - A) * t) - 1) / (B * exp ((B - A) * t) - A)`, with initiation rate
`ν₁` per normal stem cell, `X` normal stem cells, and `A = mvkRootA α β μ`,
`B = mvkRootB α β μ` (Moolgavkar, Dewanji and Venzon 1988). -/
noncomputable def mvkHazard (ν₁ X α β μ t : ℝ) : ℝ :=
  ν₁ * X * μ * (Real.exp ((mvkRootB α β μ - mvkRootA α β μ) * t) - 1) /
    (mvkRootB α β μ * Real.exp ((mvkRootB α β μ - mvkRootA α β μ) * t) - mvkRootA α β μ)

/-- The exact probability of no malignant cell by age `t` in the two-stage clonal expansion
model: `((B - A) * exp (B * t) / (B * exp ((B - A) * t) - A)) ^ (ν₁ * X / α)`, with
`A = mvkRootA α β μ` and `B = mvkRootB α β μ` (Moolgavkar, Dewanji and Venzon 1988). -/
noncomputable def mvkSurvival (ν₁ X α β μ t : ℝ) : ℝ :=
  ((mvkRootB α β μ - mvkRootA α β μ) * Real.exp (mvkRootB α β μ * t) /
    (mvkRootB α β μ * Real.exp ((mvkRootB α β μ - mvkRootA α β μ) * t) - mvkRootA α β μ)) ^
    (ν₁ * X / α)

/-- **Moolgavkar–Venzon–Knudson two-stage clonal expansion hazard theorem** (Moolgavkar and
Venzon 1979; Moolgavkar and Knudson 1981; Moolgavkar, Dewanji and Venzon 1988). Let
`ν₁ > 0` be the initiation rate per normal stem cell, `X > 0` the number of normal stem cells,
`α > 0` the division rate, `β ≥ 0` the death or differentiation rate and `μ > 0` the malignant
transformation rate of initiated cells. Let `P` be any solution on `[0, ∞)` (derivatives within
`[0, ∞)`) of the Kolmogorov backward equation `P' = α * P ^ 2 + β - (α + β + μ) * P` with
`P 0 = 1` for the probability that one initiated cell has produced no malignant cell, and let
`S t = exp (-(ν₁ * X * ∫ s in 0..t, (1 - P s)))` be the probability of no malignant cell by age
`t` when initiated cells arise as a Poisson process of rate `ν₁ * X`. Write
`A = mvkRootA α β μ`, `B = mvkRootB α β μ` and `h = mvkHazard ν₁ X α β μ`. Then:

1. (Roots) `A < 0 < B`, and `A` and `B` are roots of `z ^ 2 + (α - β - μ) * z - α * μ = 0`;
2. (Single clone) for every `t ≥ 0`, `P t = 1 - h t / (ν₁ * X)` and `0 < P t ≤ 1`;
3. (Survival) for every `t ≥ 0`, `S t = mvkSurvival ν₁ X α β μ t`;
4. (Hazard) for every `t > 0`, `S` has derivative `-(h t * S t)` at `t`, so `h t = -S' t / S t`
   is the cancer hazard;
5. (Small ages) `h 0 = 0` and `h` has derivative `ν₁ * X * μ` at `0`;
6. (Plateau) `h` is strictly increasing on `[0, ∞)`, `h t < ν₁ * X * μ / B` for every `t ≥ 0`,
   and `h t → ν₁ * X * μ / B` as `t → ∞`. -/
theorem_wanted mvk_two_stage_clonal_expansion_hazard
    (ν₁ X α β μ : ℝ) (hν₁ : 0 < ν₁) (hX : 0 < X) (hα : 0 < α) (hβ : 0 ≤ β) (hμ : 0 < μ)
    (P : ℝ → ℝ)
    (hP : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt P (α * P t ^ 2 + β - (α + β + μ) * P t) (Set.Ici 0) t)
    (hP0 : P 0 = 1) :
    let A := mvkRootA α β μ
    let B := mvkRootB α β μ
    let h := mvkHazard ν₁ X α β μ
    let S : ℝ → ℝ := fun t => Real.exp (-(ν₁ * X * ∫ s in (0 : ℝ)..t, (1 - P s)))
    A < 0 ∧ 0 < B ∧
    A ^ 2 + (α - β - μ) * A - α * μ = 0 ∧ B ^ 2 + (α - β - μ) * B - α * μ = 0 ∧
    (∀ t : ℝ, 0 ≤ t → P t = 1 - h t / (ν₁ * X) ∧ 0 < P t ∧ P t ≤ 1) ∧
    (∀ t : ℝ, 0 ≤ t → S t = mvkSurvival ν₁ X α β μ t) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt S (-(h t * S t)) t) ∧
    h 0 = 0 ∧ HasDerivAt h (ν₁ * X * μ) 0 ∧
    StrictMonoOn h (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → h t < ν₁ * X * μ / B) ∧
    Tendsto h atTop (𝓝 (ν₁ * X * μ / B))

/-! ## Perthame–Quirós–Vázquez Hele–Shaw limit of tumor growth -/

/-- The pressure law `m / (m - 1) * n ^ (m - 1)` of the porous-medium tumor model with stiffness
exponent `m > 1`, at cell density `n` (Perthame, Quirós and Vázquez 2014, eq. (1.3) with
maximal packing density `1`). -/
noncomputable def tumorPressure (m n : ℝ) : ℝ :=
  m / (m - 1) * n ^ (m - 1)

/-- A space-time test function on `Q = (0, ∞) × ℝ^d`: a `C^∞` function of `(t, x)` with compact
support contained in `(0, ∞) × ℝ^d`. -/
def IsSpaceTimeTestFunction {d : ℕ} (φ : ℝ → E d → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
    tsupport (Function.uncurry φ) ⊆ Set.Ioi 0 ×ˢ Set.univ

/-- **Bounded weak solution of the porous-medium tumor model** (Perthame, Quirós and Vázquez
2014, eq. (2.1)). For a growth rate `G`, a stiffness exponent `m` and an initial density `n₀`,
the density `n` is a bounded weak solution of `∂t n = Δ (n ^ m) + n * G (tumorPressure m n)`,
`n 0 = n₀`, on `[0, ∞) × ℝ^d` when:

1. `n t x ≥ 0` for `t ≥ 0`, `n` is bounded above on `[0, T] × ℝ^d` and integrable on
   `(0, T) × ℝ^d` for every `T > 0`;
2. every `n t` with `t ≥ 0` is integrable, `t ↦ n t` is continuous from `[0, ∞)` into
   `L¹(ℝ^d)`, and `n 0 = n₀`;
3. for every space-time test function `φ`,
   `∫∫ (n * ∂t φ + n ^ m * Δ φ + n * G (tumorPressure m n) * φ) = 0`.

Since `n * ∇(tumorPressure m n) = ∇(n ^ m)`, item 3 is the distributional form of
`∂t n - div (n ∇p) = n * G p` with `p = tumorPressure m n`. -/
def IsPorousMediumTumorSolution {d : ℕ} (G : ℝ → ℝ) (m : ℝ) (n₀ : E d → ℝ) (n : ℝ → E d → ℝ) :
    Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ x, 0 ≤ n t x) ∧
  (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x, n t x ≤ C) ∧
  (∀ T : ℝ, 0 < T → IntegrableOn (Function.uncurry n) (Set.Ioo 0 T ×ˢ Set.univ)) ∧
  (∀ t : ℝ, 0 ≤ t → Integrable (n t)) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ →
    Tendsto (fun t => ∫ x, |n t x - n t₀ x|) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
  n 0 = n₀ ∧
  ∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
    ∫ z : ℝ × E d,
      (n z.1 z.2 * deriv (fun s => φ s z.2) z.1 + n z.1 z.2 ^ m * Δ (φ z.1) z.2 +
        n z.1 z.2 * G (tumorPressure m (n z.1 z.2)) * φ z.1 z.2) = 0

/-- **Perthame–Quirós–Vázquez Hele–Shaw limit of the porous-medium tumor model** (Perthame,
Quirós and Vázquez 2014; arXiv:1301.2612, Theorems 2.1, 2.3 and 2.4 and the paragraph following
Theorem 2.4). Let the growth rate `G : ℝ → ℝ` be `C¹` with `G' p < 0` for every `p` and
`G pH = 0` for a homeostatic pressure `pH > 0` (`_hpH` is retained from the source; `pH ≤ 0`
gives the trivial or vacuous zero-density case). For every stiffness exponent `m > 1` let `n m` be
a bounded weak solution of the porous-medium tumor model with growth rate `G` and initial density
`n₀ m`, and assume, for every `m > 1`:

- `0 ≤ n₀ m x` and `tumorPressure m (n₀ m x) ≤ pH` for every `x`;
- `n₀ m` and `n₀lim` are integrable and `∫ |n₀ m - n₀lim| → 0` as `m → ∞`;
- for every coordinate `i`, `n₀ m` has an integrable weak partial derivative `g` in direction `i`
  on `ℝ^d` with `∫ |g| ≤ C`;
- `n₀ m x = 0` whenever `‖x‖ > Rsupp`.

Then there are a limit density `nInf`, a limit pressure `pInf` and a field `Dp : ℝ → ℝ^d → ℝ^d`
such that:

1. (Strong convergence) for every `T > 0`, `nInf` and `pInf` are integrable on
   `(0, T) × ℝ^d`, and `n m → nInf` and `tumorPressure m (n m) → pInf` in `L¹((0, T) × ℝ^d)`
   as `m → ∞` (along the whole family, not only a subsequence);
2. (Hele–Shaw graph) for almost every `(t, x) ∈ (0, ∞) × ℝ^d`, `0 ≤ nInf t x ≤ 1`,
   `0 ≤ pInf t x ≤ pH` and `pInf t x * (1 - nInf t x) = 0`, so `nInf = 1` where `pInf > 0`;
3. (Initial trace) every `nInf t` with `t ≥ 0` is integrable, `nInf 0 = n₀lim`, and
   `t ↦ nInf t` is continuous from `[0, ∞)` into `L¹(ℝ^d)`;
4. (Limit equation) `∂t nInf = Δ pInf + nInf * G pInf` in distributions on `(0, ∞) × ℝ^d`: for
   every space-time test function `φ`,
   `∫∫ (nInf * ∂t φ + pInf * Δ φ + nInf * G pInf * φ) = 0`;
5. (Pressure gradient) `Dp` is in `L²((0, T) × ℝ^d)` for every `T > 0` and is the distributional
   spatial gradient of `pInf` on `(0, ∞) × ℝ^d`: for every space-time test function `φ`,
   `∫∫ pInf • ∇ₓ φ = -∫∫ φ • Dp`;
6. (Complementarity relation) for almost every `t > 0`, `x ↦ ‖Dp t x‖ ^ 2` and
   `x ↦ pInf t x * G (pInf t x)` are integrable and
   `∫ (-‖Dp t x‖ ^ 2 + pInf t x * G (pInf t x)) dx = 0`, the integrated form of
   `pInf * (Δ pInf + G pInf) = 0`. -/
theorem_wanted perthame_quiros_vazquez_hele_shaw_limit
    {d : ℕ} (G : ℝ → ℝ) (pH : ℝ) (_hpH : 0 < pH) (hG : ContDiff ℝ 1 G)
    (hG' : ∀ p : ℝ, deriv G p < 0) (hGpH : G pH = 0)
    (n₀ : ℝ → E d → ℝ) (n₀lim : E d → ℝ)
    (hn₀_nonneg : ∀ m : ℝ, 1 < m → ∀ x, 0 ≤ n₀ m x)
    (hn₀_pressure : ∀ m : ℝ, 1 < m → ∀ x, tumorPressure m (n₀ m x) ≤ pH)
    (hn₀_int : ∀ m : ℝ, 1 < m → Integrable (n₀ m)) (hn₀lim_int : Integrable n₀lim)
    (hn₀_lim : Tendsto (fun m => ∫ x, |n₀ m x - n₀lim x|) atTop (𝓝 0))
    (C : ℝ)
    (hn₀_grad : ∀ m : ℝ, 1 < m → ∀ i : Fin d, ∃ g : E d → ℝ,
      Integrable g ∧ IsWeakPartialDerivOn Set.univ i (n₀ m) g ∧ ∫ x, |g x| ≤ C)
    (Rsupp : ℝ) (hn₀_supp : ∀ m : ℝ, 1 < m → ∀ x, Rsupp < ‖x‖ → n₀ m x = 0)
    (n : ℝ → ℝ → E d → ℝ)
    (hn : ∀ m : ℝ, 1 < m → IsPorousMediumTumorSolution G m (n₀ m) (n m)) :
    ∃ (nInf pInf : ℝ → E d → ℝ) (Dp : ℝ → E d → E d),
      (∀ T : ℝ, 0 < T →
        IntegrableOn (Function.uncurry nInf) (Set.Ioo 0 T ×ˢ Set.univ) ∧
        IntegrableOn (Function.uncurry pInf) (Set.Ioo 0 T ×ˢ Set.univ) ∧
        Tendsto (fun m => ∫ z : ℝ × E d in Set.Ioo 0 T ×ˢ Set.univ,
          |n m z.1 z.2 - nInf z.1 z.2|) atTop (𝓝 0) ∧
        Tendsto (fun m => ∫ z : ℝ × E d in Set.Ioo 0 T ×ˢ Set.univ,
          |tumorPressure m (n m z.1 z.2) - pInf z.1 z.2|) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E d)))),
        0 ≤ nInf z.1 z.2 ∧ nInf z.1 z.2 ≤ 1 ∧ 0 ≤ pInf z.1 z.2 ∧ pInf z.1 z.2 ≤ pH ∧
        pInf z.1 z.2 * (1 - nInf z.1 z.2) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (nInf t)) ∧ nInf 0 = n₀lim ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ →
        Tendsto (fun t => ∫ x, |nInf t x - nInf t₀ x|) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
      (∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
        ∫ z : ℝ × E d, (nInf z.1 z.2 * deriv (fun s => φ s z.2) z.1 +
          pInf z.1 z.2 * Δ (φ z.1) z.2 + nInf z.1 z.2 * G (pInf z.1 z.2) * φ z.1 z.2) = 0) ∧
      (∀ T : ℝ, 0 < T →
        MemLp (fun z : ℝ × E d => Dp z.1 z.2) 2 (volume.restrict (Set.Ioo 0 T ×ˢ Set.univ))) ∧
      (∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
        ∫ z : ℝ × E d, pInf z.1 z.2 • gradient (φ z.1) z.2 =
          -∫ z : ℝ × E d, φ z.1 z.2 • Dp z.1 z.2) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun x => ‖Dp t x‖ ^ 2) ∧ Integrable (fun x => pInf t x * G (pInf t x)) ∧
        ∫ x, (-‖Dp t x‖ ^ 2 + pInf t x * G (pInf t x)) = 0

end WantedExt.Biology.ClonalCarcinogenesisTumorGrowthWanted
