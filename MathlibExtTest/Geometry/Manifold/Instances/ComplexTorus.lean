/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.ComplexTorus

/-!
# Tests for complex tori as compact complex manifolds

These examples check the manifold, compactness, connectedness and separation instances on a
complex torus, the smoothness of the quotient map, the description of its charts, the local
constancy of lattice-valued functions, and the analyticity of lifts of lattice translations.
-/

@[expose] public section

open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.Instances.ComplexTorus

variable (L : PeriodPair)

-- A complex torus is a compact Hausdorff analytic manifold modelled on `ℂ`.
example : CompactSpace (ℂ ⧸ L.lattice) ∧ T2Space (ℂ ⧸ L.lattice) := ⟨inferInstance, inferInstance⟩

example : ConnectedSpace (ℂ ⧸ L.lattice) := inferInstance

example : IsManifold 𝓘(ℂ) ω (ℂ ⧸ L.lattice) := inferInstance

-- In particular it is a smooth manifold.
example : IsManifold 𝓘(ℂ) ∞ (ℂ ⧸ L.lattice) := inferInstance

-- The quotient map is smooth, and a local diffeomorphism.
example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice) :=
  L.contMDiff_mk.of_le (by simp)

example (x : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice) x :=
  L.isLocalDiffeomorph_mk x

-- The chart at `q` sends `q` to a representative of `q`.
example (q : ℂ ⧸ L.lattice) : (Submodule.Quotient.mk (chartAt ℂ q q) : ℂ ⧸ L.lattice) = q :=
  L.mk_apply_of_mem_atlas (chart_mem_atlas ℂ q) (mem_chart_source ℂ q)

-- A continuous lattice-valued function on `ℂ` is constant near every point.
example {f : ℂ → ℂ} (hf : Continuous f) (hfL : ∀ z, f z ∈ L.lattice) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝 z₀, f z = f z₀ :=
  L.eventually_eq_of_continuousOn_mem_lattice isOpen_univ hf.continuousOn (fun z _ ↦ hfL z)
    (Set.mem_univ z₀)

-- Translation by a lattice element induces the identity on the torus, so its lift is analytic.
example (w : ℂ) (hw : w ∈ L.lattice) : ContDiffOn ℂ ω (fun z ↦ z + w) Set.univ :=
  L.contDiffOn_of_mk_eq isOpen_univ (by fun_prop) fun z _ ↦
    (Submodule.Quotient.eq _).2 (by simpa using hw)

end MathlibExtTest.Geometry.Manifold.Instances.ComplexTorus
