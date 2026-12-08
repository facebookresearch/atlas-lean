/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleGaloisTorsor

/-!
# Tests for the étale torsor of a Galois covering
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmallEtaleGaloisTorsor

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {M : Type u} [AddCommGroup M]

/-- A Galois covering gives a torsor under the sheaf of locally constant functions. -/
noncomputable example (G : Scheme.Etale.GaloisCovering X M) (R : Type (u + 1)) [Ring R]
    [Module R M] : SheafTorsor (Scheme.Etale.locallyConstantModuleSheaf X R M) :=
  G.torsor R

/-- The action of the zero function is trivial. -/
example (G : Scheme.Etale.GaloisCovering X M) {U : X.Etale} (p : U ⟶ G.P) : G.smul p 0 = p :=
  G.smul_zero p

/-- For a point `p`, every point is `p · s` for exactly one locally constant `s`. -/
example (G : Scheme.Etale.GaloisCovering X M) {U : X.Etale} (p q : U ⟶ G.P) :
    ∃! s : LocallyConstant U.left M, G.smul p s = q :=
  Function.Bijective.existsUnique ⟨G.smul_injective p, G.smul_surjective p⟩ q

/-- Restricting `p · s` along `f` gives `(f ≫ p) · (s ∘ f)`. -/
example (G : Scheme.Etale.GaloisCovering X M) {U V : X.Etale} (p : U ⟶ G.P)
    (s : LocallyConstant U.left M) (f : V ⟶ U) :
    f ≫ G.smul p s = G.smul (f ≫ p) (s.comap ⟨f.left, f.left.continuous⟩) :=
  G.comp_smul_eq p s f

end MathlibExtTest.AlgebraicGeometry.SmallEtaleGaloisTorsor
