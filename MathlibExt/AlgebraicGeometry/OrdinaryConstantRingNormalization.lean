/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Moore normalization of constant coefficient rings

All face maps of a constant simplicial algebra are identities. Thus a positive Moore chain
degree, which is killed by its last face, vanishes. In degree zero the normalized inclusion is
the top subobject; extension to cochains puts zeroes in positive cochain degrees.
-/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open OrdinarySchemeModuleFamilies SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem constantChain_succ (A : OrdinaryAlgebras) (n : ℕ) :
    IsZero ((normalizedChain (constantCoefficients.obj A)).X (n + 1)) := by
  let X := constantCoefficients.obj A ⋙ toModules ℤ
  let ι := (NormalizedMooreComplex.objX X (n + 1)).arrow
  have hh := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n
    (0 : Fin (n + 1)) (by simp)
  have hface : SimplicialObject.δ X (0 : Fin (n + 1)).succ = 𝟙 _ := by
    change (toModules ℤ).map (𝟙 A) = 𝟙 _
    exact (toModules ℤ).map_id _
  rw [hface] at hh
  have hι : ι = 0 := ((Category.comp_id ι).symm).trans hh
  have hm : Mono ι := inferInstanceAs (Mono (NormalizedMooreComplex.objX X (n + 1)).arrow)
  have hz := IsZero.of_mono_eq_zero ι hι
  exact hz

/-- Identify the native normalization of every constant ordinary ring, including zero rings. -/
noncomputable def ordinary_constant_ring_source (A : OrdinaryAlgebras)
    (N : ShuffleAlgebraFunctor ℤ) : ConstantRingSource A N := by
  let M := constantCoefficients.obj A
  let X := M ⋙ toModules ℤ
  let e := (N.model M).complexIso
  let ev (n : ℤ) := (HomologicalComplex.eval (ModuleCat ℤ) (.up ℤ) n).mapIso e
  let e₀ : X.obj (op ⦋0⦌) ≅ ModuleCat.of ℤ A :=
    (AddEquiv.refl (A : Type)).toIntLinearEquiv.toModuleIso
  let top := asIso (⊤ : Subobject (X.obj (op ⦋0⦌))).arrow
  let z : (normalizedChain M).X 0 ≅ ModuleCat.of ℤ A := top ≪≫ e₀
  refine { degree_zero := ev 0 ≪≫ normalizedDegreeIso M 0 ≪≫ z,
           coefficient_zero := ?_, off_zero := ?_ }
  · intro a
    rfl
  · intro i hi
    apply IsZero.of_iso _ (ev i)
    cases i with
    | ofNat n =>
      have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (by
        intro h; subst n; exact hi rfl)
      apply (normalizedChain M).isZero_extend_X (ComplexShape.embeddingUpIntLE 0)
      intro k
      simp only [ComplexShape.embeddingUpIntLE_f]
      change 0 - (k : ℤ) ≠ (n : ℤ)
      omega
    | negSucc n =>
      exact (constantChain_succ A n).of_iso (normalizedDegreeIso M (n + 1))

end MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
