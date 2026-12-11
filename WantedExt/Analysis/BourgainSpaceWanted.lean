/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BourgainSpaceWanted

open MeasureTheory
open scoped FourierTransform

abbrev Spatial (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Core (d : ℕ) := SchwartzMap (Spatial (d + 1)) ℂ

def spacetimePoint (d : ℕ) (t : ℝ) (x : Spatial d) : Spatial (d + 1) :=
  WithLp.toLp 2 (Fin.cons t (fun i => x i))

def euclideanCore (d : ℕ) (u : Core d) (t : ℝ) (x : Spatial d) : ℂ :=
  u (spacetimePoint d t x)

def torusCore (d : ℕ) (u : Core d) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' n : Fin d → ℤ, u (spacetimePoint d t
    (WithLp.toLp 2 (fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).val + (n i : ℝ))))

def euclideanFourier (d : ℕ) (u : Core d) (z : ℝ × Spatial d) : ℂ :=
  (𝓕 u) (spacetimePoint d z.1 z.2)

def torusFourier (d : ℕ) (u : Core d) (z : ℝ × (Fin d → ℤ)) : ℂ :=
  𝓕 (fun t : ℝ => UnitAddTorus.mFourierCoeff (torusCore d u t) z.2) z.1

def bracket (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)

def weightedFourier {Ξ : Type} (s b : ℝ) (h radius : Ξ → ℝ)
    (F : ℝ × Ξ → ℂ) (z : ℝ × Ξ) : ℂ :=
  ((bracket (radius z.2)) ^ s * (bracket (z.1 - h z.2)) ^ b : ℝ) • F z

structure BourgainModel (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) where
  globalSpace : ClosedSubmodule ℂ (Lp ℂ 2 ((volume : Measure ℝ).prod ν))
  vanishing : Set ℝ → ClosedSubmodule ℂ globalSpace

def IsBourgainModel {Ξ M S : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (s b : ℝ) (h radius : Ξ → ℝ) (F : S → ℝ × Ξ → ℂ)
    (eval : S → ℝ → M → ℂ) (X : BourgainModel Ξ ν) : Prop :=
  X.globalSpace = (Submodule.span ℂ
    {v : Lp ℂ 2 ((volume : Measure ℝ).prod ν) | ∃ u : S,
      ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
        v = hu.toLp (weightedFourier s b h radius (F u))}).closure ∧
  CompleteSpace X.globalSpace ∧
  (∀ (u : S) (hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν))
      (v : X.globalSpace),
    (v : Lp ℂ 2 ((volume : Measure ℝ).prod ν)) = hu.toLp (weightedFourier s b h radius (F u)) →
    ‖v‖ = Real.sqrt (∫ z : ℝ × Ξ,
      (bracket (radius z.2)) ^ (2 * s) *
        (bracket (z.1 - h z.2)) ^ (2 * b) * ‖F u z‖ ^ 2 ∂(volume : Measure ℝ).prod ν)) ∧
  ∀ I : Set ℝ, I.Nonempty → Set.OrdConnected I → (IsOpen I ∨ IsClosed I) →
    X.vanishing I = (Submodule.span ℂ
      {v : X.globalSpace | ∃ u : S,
        ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
          (v : Lp ℂ 2 ((volume : Measure ℝ).prod ν)) =
            hu.toLp (weightedFourier s b h radius (F u)) ∧
          ∀ t ∈ I, ∀ x : M, eval u t x = 0}).closure ∧
    ∀ q : X.globalSpace ⧸ (X.vanishing I).toSubmodule,
      ‖q‖ = sInf {r : ℝ | ∃ v : X.globalSpace,
        (Submodule.Quotient.mk v : X.globalSpace ⧸ (X.vanishing I).toSubmodule) = q ∧
        r = ‖v‖}

/-- **Bourgain Fourier restriction norm space `X^{s,b}`.** For real `s,b` and continuous
real dispersions on the duals of `ℝ^d` and `(ℝ/ℤ)^d`, respectively, the two components
are the Hilbert completions of the finite-norm Schwartz cores with
`‖u‖² = ∫_ℝ ∫_{M̂} ⟨ξ⟩^{2s} ⟨τ-h(ξ)⟩^{2b} |ũ(τ,ξ)|² dξ dτ`,
where `⟨r⟩ = sqrt(1+r²)` and
`ũ(τ,ξ) = ∫_ℝ ∫_M u(t,x) exp(-2πi(tτ+x·ξ)) dx dt`.
The Euclidean dual has Lebesgue measure, and the integer dual has counting measure.
The torus core consists of spatial periodizations of Euclidean Schwartz functions;
its transform uses the normalized unit-torus Fourier coefficients and the time Fourier
transform. Each completion is realized as the closed span of its weighted Fourier image
in `L²`, with the inherited Hilbert norm. The closed span uses only core functions whose weighted
Fourier transforms belong to `L²`.

For every nonempty open or closed interval `I`, including a closed singleton, restriction
means the completed quotient by the closed span of core functions vanishing on `I`.
Thus `X^{s,b}(I) = X^{s,b}/N_I`, and its norm is
`‖q‖ = inf {‖v‖ : v ∈ X^{s,b}, v + N_I = q}` over all global extensions.
This completion-of-core-restrictions convention specifies restriction without assigning
pointwise values to arbitrary completed elements.

Source: J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets
and applications to nonlinear evolution equations, Part I: Schrödinger equations* (1993),
[DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).

Source: T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis* (2006), §2.6 (global
weighted norms, in the author's Fourier convention),
[DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106). -/
def_wanted bourgainSpace (d : ℕ) (s b : ℝ)
    (hE : Spatial d → ℝ) (_hE : Continuous hE)
    (hT : (Fin d → ℤ) → ℝ) (_hT : Continuous hT) :
    {X : BourgainModel (Spatial d) volume //
      IsBourgainModel volume s b hE (fun ξ => ‖ξ‖)
        (euclideanFourier d) (euclideanCore d) X} ×
    {X : BourgainModel (Fin d → ℤ) Measure.count //
      IsBourgainModel Measure.count s b hT
        (fun ξ => ‖(WithLp.toLp 2 (fun i => (ξ i : ℝ)) : Spatial d)‖)
        (torusFourier d) (torusCore d) X}

end MathlibExt.Analysis.BourgainSpaceWanted
