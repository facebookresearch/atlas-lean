/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sobolev and Bochner–Sobolev classes on a space-time cylinder

The function spaces in which strong solutions of evolution equations on a domain `U ⊆ ℝⁿ` over a
time interval `(0, T)` live: Sobolev spaces `W^{k,p}(U)` of any order, the Bochner spaces
`L^q(0, T; W^{k,p}(U))`, `C([0, T]; H^k(U))`, `H¹(0, T; H^k(U))` and `H¹(0, T; (H¹(U))')`, and
the weak forms of the homogeneous Neumann condition `∂ₙ f = 0` and of the impermeability condition
`w · n = 0` on `∂U`.

A time-dependent function is a map `f : ℝ → ℝⁿ → ℝ`, `f t` being its spatial profile at time `t`;
the cylinder is `Q = (0, T) × U` (`cylinder T U`) with Lebesgue measure.

* Weak derivatives of order `m` (a multi-index) on `U` are tested against `C_c^∞(U)`
  (`IsTestFunctionOn`), and the norm of a weak derivative is the infimum of the `L^p(U)` norms of
  the (almost everywhere equal) weak derivatives, `⊤` if there is none (`weakDerivNorm`). The
  `W^{k,p}(U)` norm is the sum of these norms over `|m| ≤ k` (`sobolevNorm`), a norm equivalent to
  the usual one.
* Bochner norms are taken slice by slice: `‖f‖_{L^q(0,T;W^{k,p}(U))}` is the `L^q(0, T)` norm of
  `t ↦ ‖f t‖_{W^{k,p}(U)}`, and membership also asks for joint measurability on `Q`; for
  `p < ∞` this is the Bochner space, since `W^{k,p}(U)` embeds injectively and continuously into
  `L^p(U)` and is separable.
* Weak time derivatives are tested against smooth functions compactly supported in `Q`. The norm
  of `∂ₜ f` in `L²(0, T; (H¹(U))')` is the least constant `C` with
  `|∬_Q f ∂ₜψ| ≤ C ‖ψ‖_{L²(0,T;H¹(U))}` for all smooth `ψ` compactly supported in
  `(0, T) × ℝⁿ` (`dualTimeDerivNorm`): these functions, restricted to `Q`, are dense in
  `L²(0, T; H¹(U))` for a smooth bounded `U`, so a finite constant is exactly a weak time
  derivative in `L²(0, T; (H¹(U))')`, and the least constant is its norm.
* The boundary conditions are imposed through Green's formula: for `f ∈ H²(U)`, `∂ₙ f = 0` on `∂U`
  exactly when `∫_U (Δf v + ∇f · ∇v) = 0` for every `v ∈ C_c^∞(ℝⁿ)`, and for `w ∈ H¹(U; ℝⁿ)`,
  `w · n = 0` on `∂U` exactly when `∫_U (div w v + w · ∇v) = 0` for every such `v`, on a bounded
  domain with smooth boundary.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.CylinderSobolev

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {n : ℕ}

/-- **Weak derivative of order `m` on an open set.** For a multi-index `m = (m₀, …, m_{n-1})` of
order `|m| = m₀ + ⋯ + m_{n-1}`, `g` is a weak derivative `D^m f` of `f` on `U` when
`∫_U f D^m ψ = (-1)^{|m|} ∫_U g ψ` for every `ψ ∈ C_c^∞(U)` (`IsTestFunctionOn`), with `D^m ψ` the
classical mixed partial derivative (`mixedDeriv`). Integrals are Lebesgue integrals, `0` when the
integrand is not integrable; the classes below ask `f` and `g` to be in `L^p(U)`, `p ≥ 1`, which
makes both integrands integrable. For `m = eᵢ` this is the first-order notion
`IsWeakPartialDerivOn`. -/
def IsWeakDerivOn (U : Set (E n)) (m : Fin n → ℕ) (f g : E n → ℝ) : Prop :=
  ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
    ∫ x in U, f x * mixedDeriv m ψ x = (-1) ^ (∑ i, m i) * ∫ x in U, g x * ψ x

/-- **`L^p` norm of a weak derivative.** `‖D^m f‖_{L^p(U)}`: the infimum of `‖g‖_{L^p(U)}` over
the almost everywhere strongly measurable weak derivatives `g` of order `m` of `f` on `U`
(`IsWeakDerivOn`). Weak derivatives agree almost everywhere on `U`, so this is the norm of any of
them, and it is `⊤` when `f` has no weak derivative of order `m`. -/
noncomputable def weakDerivNorm (U : Set (E n)) (p : ℝ≥0∞) (m : Fin n → ℕ) (f : E n → ℝ) :
    ℝ≥0∞ :=
  ⨅ (g : E n → ℝ) (_ : AEStronglyMeasurable g (volume.restrict U) ∧ IsWeakDerivOn U m f g),
    eLpNorm g p (volume.restrict U)

/-- **Multi-indices of order at most `k`.** The finite set of `m : Fin n → ℕ` with
`m₀ + ⋯ + m_{n-1} ≤ k`. -/
def multiIndices (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter fun m => ∑ i, m i ≤ k

/-- **Sobolev norm `‖f‖_{W^{k,p}(U)}`.** The sum of `‖D^m f‖_{L^p(U)}` (`weakDerivNorm`) over the
multi-indices `m` of order `|m| ≤ k`, the order-`0` term being `‖f‖_{L^p(U)}` for
`f ∈ L^p(U)`. It is equivalent to the norm `(∑_{|m| ≤ k} ‖D^m f‖_{L^p}^p)^{1/p}`, and it is
`⊤` when some weak derivative of order at most `k` is missing. -/
noncomputable def sobolevNorm (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) (f : E n → ℝ) : ℝ≥0∞ :=
  ∑ m ∈ multiIndices n k, weakDerivNorm U p m f

/-- **Sobolev space `W^{k,p}(U)`.** `f ∈ L^p(U)` has, for every multi-index `m` with `|m| ≤ k`, a
weak derivative `D^m f ∈ L^p(U)` on `U`: `f ∈ L^p(U)` and `‖f‖_{W^{k,p}(U)} < ∞`
(`sobolevNorm`). `H^k(U)` is `W^{k,2}(U)`. -/
def MemSobolevOn (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) (f : E n → ℝ) : Prop :=
  MemLp f p (volume.restrict U) ∧ sobolevNorm k p U f < ⊤

/-- **Space-time cylinder.** `Q = (0, T) × U ⊆ ℝ × ℝⁿ`, time first. -/
def cylinder (T : ℝ) (U : Set (E n)) : Set (ℝ × E n) :=
  Ioo 0 T ×ˢ U

/-- **Bochner–Sobolev norm `‖f‖_{L^q(0,T;W^{k,p}(U))}`.** The `L^q(0, T)` norm of
`t ↦ ‖f t‖_{W^{k,p}(U)}` (`sobolevNorm`); for `q = ∞` it is the essential supremum. -/
noncomputable def lqSobolevNorm (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n))
    (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => sobolevNorm k p U (f t)) q (volume.restrict (Ioo 0 T))

/-- **Bochner–Sobolev space `L^q(0, T; W^{k,p}(U))`.** `f` is almost everywhere strongly
measurable on the cylinder `(0, T) × U`, `f t ∈ W^{k,p}(U)` for almost every `t ∈ (0, T)`, and
`‖f‖_{L^q(0,T;W^{k,p}(U))} < ∞` (`lqSobolevNorm`). For `k = 0` it is the mixed Lebesgue space
`L^q(0, T; L^p(U))`. -/
def MemLqSobolev (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n))
    (f : ℝ → E n → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry f) (volume.restrict (cylinder T U)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemSobolevOn k p U (f t)) ∧
    lqSobolevNorm q k p T U f < ⊤

/-- **Norm of `C([0, T]; H^k(U))`.** `sup_{t ∈ [0, T]} ‖f t‖_{H^k(U)}` (`sobolevNorm` with
`p = 2`). -/
noncomputable def cSobolevNorm (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 T, sobolevNorm k 2 U (f t)

/-- **Space `C([0, T]; H^k(U))`.** `f t ∈ H^k(U)` for every `t ∈ [0, T]`, and `t ↦ f t` is
continuous on `[0, T]` into `H^k(U)`: `‖f s - f t‖_{H^k(U)} → 0` as `s → t` within `[0, T]`. The
values `f t` are those of the continuous representative, so `f 0` and `f T` are its initial and
final values. -/
def MemCSobolev (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemSobolevOn k 2 U (f t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun s => sobolevNorm k 2 U (f s - f t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- **Time derivative.** `∂ₜψ (t, x)`, the derivative of `s ↦ ψ s x` at `t` (`0` where it does not
exist). -/
noncomputable def timeDeriv (ψ : ℝ → E n → ℝ) (t : ℝ) (x : E n) : ℝ :=
  deriv (fun s => ψ s x) t

/-- **Test function on the cylinder.** `ψ` is smooth on `ℝ × ℝⁿ` and compactly supported, with
support in `(0, T) × U`: `ψ ∈ C_c^∞((0, T) × U)`. -/
def IsCylinderTestFunction (T : ℝ) (U : Set (E n)) (ψ : ℝ → E n → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧ HasCompactSupport (Function.uncurry ψ) ∧
    tsupport (Function.uncurry ψ) ⊆ cylinder T U

/-- **Weak time derivative on the cylinder.** `g` is the weak derivative `∂ₜ f` of `f` on
`Q = (0, T) × U` when `∬_Q f ∂ₜψ = -∬_Q g ψ` for every `ψ ∈ C_c^∞(Q)`
(`IsCylinderTestFunction`). For `f, g ∈ L²(0, T; L²(U))` this is the `L²(U)`-valued weak
time derivative. -/
def IsWeakTimeDerivOn (T : ℝ) (U : Set (E n)) (f g : ℝ → E n → ℝ) : Prop :=
  ∀ ψ : ℝ → E n → ℝ, IsCylinderTestFunction T U ψ →
    ∫ p in cylinder T U, f p.1 p.2 * timeDeriv ψ p.1 p.2 =
      -∫ p in cylinder T U, g p.1 p.2 * ψ p.1 p.2

/-- **Norm of `∂ₜ f` in `L²(0, T; H^k(U))`.** The infimum of `‖g‖_{L²(0,T;H^k(U))}` over the
almost everywhere strongly measurable weak time derivatives `g` of `f` on `(0, T) × U`
(`IsWeakTimeDerivOn`); `⊤` if there is none. -/
noncomputable def timeDerivNorm (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → E n → ℝ) (_ : AEStronglyMeasurable (Function.uncurry g)
      (volume.restrict (cylinder T U)) ∧ IsWeakTimeDerivOn T U f g),
    lqSobolevNorm 2 k 2 T U g

/-- **Space `H¹(0, T; H^k(U))`.** `f ∈ L²(0, T; H^k(U))` (`MemLqSobolev`) has a weak time
derivative `∂ₜ f ∈ L²(0, T; H^k(U))` on `(0, T) × U` (`IsWeakTimeDerivOn`). -/
def MemH1TimeSobolev (k : ℕ) (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : Prop :=
  MemLqSobolev 2 k 2 T U f ∧ ∃ g, IsWeakTimeDerivOn T U f g ∧ MemLqSobolev 2 k 2 T U g

/-- **`L²(0, T; H¹(U))` norm.** `(∫₀ᵀ (‖f t‖²_{L²(U)} + ∑ᵢ ‖∂ᵢ f t‖²_{L²(U)}) dt)^{1/2}`, the
Hilbert norm of `L²(0, T; H¹(U))`, with the weak partial derivatives measured by
`weakDerivNorm` (`⊤` when one is missing on a set of times of positive measure). -/
noncomputable def l2H1Norm (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioo 0 T, (eLpNorm (f t) 2 (volume.restrict U) ^ 2 +
      ∑ i, weakDerivNorm U 2 (Pi.single i 1) (f t) ^ 2)) ^ (1 / 2 : ℝ)

/-- **Test function for `(H¹(U))'`-valued time derivatives.** `ψ` is smooth on `ℝ × ℝⁿ` and
compactly supported, with support in `(0, T) × ℝⁿ`: it vanishes near `t = 0` and `t = T` but not
necessarily on `∂U`, so its restrictions to `U` exhaust `C^∞(Ū)` in space. -/
def IsTimeTestFunction (T : ℝ) (ψ : ℝ → E n → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧ HasCompactSupport (Function.uncurry ψ) ∧
    tsupport (Function.uncurry ψ) ⊆ Ioo 0 T ×ˢ univ

/-- **`L²(0, T; H¹(U))` norm of a smooth function.** `(∬_Q ψ² + |∇ₓψ|²)^{1/2}` on
`Q = (0, T) × U`, with the classical spatial partial derivatives `∂ᵢψ (t, ·)`. -/
noncomputable def smoothL2H1Norm (T : ℝ) (U : Set (E n)) (ψ : ℝ → E n → ℝ) : ℝ :=
  √(∫ p in cylinder T U, (ψ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (ψ p.1) p.2 ^ 2))

/-- **Norm of `∂ₜ f` in `L²(0, T; (H¹(U))')`.** The least `C ≥ 0` with
`|∬_Q f ∂ₜψ| ≤ C ‖ψ‖_{L²(0,T;H¹(U))}` for every smooth `ψ` compactly supported in `(0, T) × ℝⁿ`
(`IsTimeTestFunction`, `smoothL2H1Norm`), `⊤` if there is none. For `f ∈ L²(0, T; H¹(U))` on a
bounded domain with smooth boundary, it is finite exactly when `f` has a weak time derivative in
`L²(0, T; (H¹(U))')`, `⟨∂ₜ f, ψ⟩ = -∬_Q f ∂ₜψ`, and it is then the norm of that derivative. -/
noncomputable def dualTimeDerivNorm (T : ℝ) (U : Set (E n)) (f : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : ∀ ψ : ℝ → E n → ℝ, IsTimeTestFunction T ψ →
      |∫ p in cylinder T U, f p.1 p.2 * timeDeriv ψ p.1 p.2| ≤ C * smoothL2H1Norm T U ψ),
    (C : ℝ≥0∞)

/-- **Weak Laplacian on an open set.** `g = Δf` weakly on `U`: `∫_U f Δψ = ∫_U g ψ` for every
`ψ ∈ C_c^∞(U)`, where `Δψ = ∑ᵢ ∂ᵢ∂ᵢψ`. -/
def IsWeakLaplacianOn (U : Set (E n)) (f g : E n → ℝ) : Prop :=
  ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
    ∫ x in U, f x * ∑ i, partialDeriv i (partialDeriv i ψ) x = ∫ x in U, g x * ψ x

/-- **Weak divergence on an open set.** `g = div w` weakly on `U` for a vector field
`w = (w₀, …, w_{n-1})`: `∫_U ∑ᵢ wᵢ ∂ᵢψ = -∫_U g ψ` for every `ψ ∈ C_c^∞(U)`. -/
def IsWeakDivergenceOn (U : Set (E n)) (w : Fin n → E n → ℝ) (g : E n → ℝ) : Prop :=
  ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ →
    ∫ x in U, ∑ i, w i x * partialDeriv i ψ x = -∫ x in U, g x * ψ x

/-- **Homogeneous Neumann condition, weak form.** `∂ₙ f = 0` on `∂U` for `f` with weak gradient
`∇f` and weak Laplacian `Δf` in `L²(U)`: there are such `∇f = (g₀, …, g_{n-1})` and `Δf = h` with
`∫_U (h v + ∑ᵢ gᵢ ∂ᵢv) = 0` for every `v ∈ C_c^∞(ℝⁿ)`. By Green's formula
`∫_U Δf v = -∫_U ∇f · ∇v + ∫_{∂U} ∂ₙ f v`, this is `∂ₙ f = 0` almost everywhere on `∂U` for
`f ∈ H²(U)` on a bounded domain with smooth boundary. -/
def HasZeroNormalDerivOn (U : Set (E n)) (f : E n → ℝ) : Prop :=
  ∃ g : Fin n → E n → ℝ, ∃ h : E n → ℝ,
    (∀ i, MemLp (g i) 2 (volume.restrict U) ∧
      IsWeakDerivOn U (Pi.single i 1) f (g i)) ∧
    MemLp h 2 (volume.restrict U) ∧ IsWeakLaplacianOn U f h ∧
    ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x in U, (h x * v x + ∑ i, g i x * partialDeriv i v x) = 0

/-- **Impermeability condition, weak form.** `w · n = 0` on `∂U` for a vector field `w` with weak
divergence `div w = h ∈ L²(U)` and `w ∈ L²(U; ℝⁿ)`: `∫_U (h v + ∑ᵢ wᵢ ∂ᵢv) = 0` for every
`v ∈ C_c^∞(ℝⁿ)`. By the divergence theorem `∫_U (div w v + w · ∇v) = ∫_{∂U} (w · n) v`, this is
`w · n = 0` almost everywhere on `∂U` for `w ∈ H¹(U; ℝⁿ)` on a bounded domain with smooth
boundary. -/
def HasZeroNormalComponentOn (U : Set (E n)) (w : Fin n → E n → ℝ) : Prop :=
  (∀ i, MemLp (w i) 2 (volume.restrict U)) ∧
    ∃ h : E n → ℝ, MemLp h 2 (volume.restrict U) ∧ IsWeakDivergenceOn U w h ∧
      ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        ∫ x in U, (h x * v x + ∑ i, w i x * partialDeriv i v x) = 0

/-- **Spatial mean.** `f̄ = |U|⁻¹ ∫_U f`, with `|U|` the Lebesgue measure of `U` (`0` if `|U|` is
`0` or infinite). -/
noncomputable def spatialMean (U : Set (E n)) (f : E n → ℝ) : ℝ :=
  (volume U).toReal⁻¹ * ∫ x in U, f x

/-! ### The zero function -/

theorem isWeakDerivOn_zero (U : Set (E n)) (m : Fin n → ℕ) :
    IsWeakDerivOn U m (0 : E n → ℝ) 0 := by
  intro ψ _
  simp

theorem weakDerivNorm_zero (U : Set (E n)) (p : ℝ≥0∞) (m : Fin n → ℕ) :
    weakDerivNorm U p m (0 : E n → ℝ) = 0 :=
  le_antisymm ((iInf₂_le (0 : E n → ℝ) ⟨aestronglyMeasurable_zero, isWeakDerivOn_zero U m⟩).trans
    (by simp)) zero_le

@[simp]
theorem sobolevNorm_zero (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) :
    sobolevNorm k p U (0 : E n → ℝ) = 0 := by
  simp [sobolevNorm, weakDerivNorm_zero]

theorem memSobolevOn_zero (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) :
    MemSobolevOn k p U (0 : E n → ℝ) :=
  ⟨MemLp.zero, by simp⟩

theorem memLqSobolev_zero (q : ℝ≥0∞) (k : ℕ) (p : ℝ≥0∞) (T : ℝ) (U : Set (E n)) :
    MemLqSobolev q k p T U (0 : ℝ → E n → ℝ) := by
  refine ⟨?_, ae_of_all _ fun t => memSobolevOn_zero k p U, ?_⟩
  · exact (aestronglyMeasurable_zero (α := ℝ × E n)).congr (ae_of_all _ fun x => rfl)
  · simp [lqSobolevNorm]

theorem memCSobolev_zero (k : ℕ) (T : ℝ) (U : Set (E n)) :
    MemCSobolev k T U (0 : ℝ → E n → ℝ) :=
  ⟨fun _ _ => memSobolevOn_zero k 2 U, fun _ _ => by simpa using tendsto_const_nhds⟩

theorem isWeakTimeDerivOn_zero (T : ℝ) (U : Set (E n)) :
    IsWeakTimeDerivOn T U (0 : ℝ → E n → ℝ) 0 := by
  intro ψ _
  simp

theorem memH1TimeSobolev_zero (k : ℕ) (T : ℝ) (U : Set (E n)) :
    MemH1TimeSobolev k T U (0 : ℝ → E n → ℝ) :=
  ⟨memLqSobolev_zero 2 k 2 T U, 0, isWeakTimeDerivOn_zero T U, memLqSobolev_zero 2 k 2 T U⟩

theorem dualTimeDerivNorm_zero (T : ℝ) (U : Set (E n)) :
    dualTimeDerivNorm T U (0 : ℝ → E n → ℝ) = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ≥0) fun ψ _ => by simp).trans (by simp)) zero_le

theorem isWeakLaplacianOn_zero (U : Set (E n)) : IsWeakLaplacianOn U (0 : E n → ℝ) 0 := by
  intro ψ _
  simp

theorem isWeakDivergenceOn_zero (U : Set (E n)) :
    IsWeakDivergenceOn U (0 : Fin n → E n → ℝ) 0 := by
  intro ψ _
  simp

theorem hasZeroNormalDerivOn_zero (U : Set (E n)) : HasZeroNormalDerivOn U (0 : E n → ℝ) :=
  ⟨0, 0, fun i => ⟨MemLp.zero, isWeakDerivOn_zero U _⟩, MemLp.zero, isWeakLaplacianOn_zero U,
    fun v _ _ => by simp⟩

theorem hasZeroNormalComponentOn_zero (U : Set (E n)) :
    HasZeroNormalComponentOn U (0 : Fin n → E n → ℝ) :=
  ⟨fun _ => MemLp.zero, 0, MemLp.zero, isWeakDivergenceOn_zero U, fun v _ _ => by simp⟩

theorem isWeakDerivOn_zero_self (U : Set (E n)) (f : E n → ℝ) : IsWeakDerivOn U 0 f f := by
  intro ψ _
  have h : mixedDeriv (0 : Fin n → ℕ) ψ = ψ := by
    rw [mixedDeriv]
    induction (List.finRange n) with
    | nil => simp
    | cons j l ih => simp
  simp [h]

theorem multiIndices_zero : multiIndices n 0 = {0} := by
  ext m
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext i
    simpa using h i
  · rintro rfl
    simp

theorem memSobolevOn_zero_order {p : ℝ≥0∞} {U : Set (E n)} {f : E n → ℝ}
    (hf : MemLp f p (volume.restrict U)) : MemSobolevOn 0 p U f := by
  refine ⟨hf, ?_⟩
  rw [sobolevNorm, multiIndices_zero, Finset.sum_singleton]
  exact lt_of_le_of_lt (iInf₂_le f ⟨hf.aestronglyMeasurable, isWeakDerivOn_zero_self U f⟩) hf

theorem l2H1Norm_zero (T : ℝ) (U : Set (E n)) : l2H1Norm T U (0 : ℝ → E n → ℝ) = 0 := by
  simp [l2H1Norm, weakDerivNorm_zero, ENNReal.zero_rpow_of_pos]

theorem memLqSobolev_top_const {k : ℕ} {p : ℝ≥0∞} {T : ℝ} {U : Set (E n)} {g : E n → ℝ}
    (hg : MemSobolevOn k p U g) : MemLqSobolev ⊤ k p T U (fun _ => g) := by
  refine ⟨?_, ae_of_all _ fun _ => hg, ?_⟩
  · have h := hg.1.aestronglyMeasurable.comp_snd (μ := volume.restrict (Ioo 0 T))
    rw [Measure.prod_restrict] at h
    exact h
  · exact memLp_top_const_eNorm (c := sobolevNorm k p U g) (by simpa using hg.2.ne)

end MathlibExt.Analysis.PDE.CylinderSobolev
