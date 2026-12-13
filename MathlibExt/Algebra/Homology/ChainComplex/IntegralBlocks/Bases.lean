/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Free
import Mathlib.Tactic

/-!
# Basis coordinates for the two terms of a boundary block
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks
universe u
variable {R : Type u} [CommRing R]

-- A basis, allowing additional summands that vanish in the degree under consideration.
def basisCoproduct {I J : Type*} {V : ModuleCat.{u} R} (b : Module.Basis I R V)
    {F : J → ModuleCat.{u} R} (l : ∀ j, F j ⟶ V) (key : I → J)
    (unit : ∀ i, F (key i) ≅ ModuleCat.of R R)
    (val : ∀ i, l (key i) ((unit i).inv (1 : R)) = b i)
    (cover : ∀ j, (∃ i, key i = j) ∨ IsZero (F j)) : IsColimit (Cofan.mk V l) := by
  let desc (t : Cofan F) := ModuleCat.ofHom (b.constr R (fun i => t.inj (key i) ((unit i).inv 1)))
  refine Cofan.IsColimit.mk _ desc ?_ ?_
  · intro t j; rcases cover j with ⟨i, rfl⟩ | h
    · apply (cancel_epi (unit i).inv).mp
      apply ModuleCat.hom_ext; apply LinearMap.ext_ring
      change (b.constr R _) (l _ ((unit i).inv 1)) = _
      rw [val, Module.Basis.constr_basis]; rfl
    · exact h.eq_of_src ..
  · intro t g hg; apply ModuleCat.hom_ext; apply b.ext; intro i
    change g (b i) = (b.constr R _) (b i)
    rw [Module.Basis.constr_basis, ← val]
    exact ConcreteCategory.congr_hom (hg (key i)) ((unit i).inv 1)

variable {U V : ModuleCat.{u} R} (f : U ⟶ V) [Mono f] {I : Type*} {m : ℕ}
variable (b : Module.Basis.SmithNormalForm f.hom.range I m)

private def rangeEquiv := LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp
  inferInstance)

def upperBasis : Module.Basis (Fin m) R U := b.bN.map (rangeEquiv f).symm

/-- **The two bases of a boundary block put its differential on a matching of basis vectors.**
In a Smith basis of a boundary inclusion, the differential of each upper basis vector is
a scalar times a distinct lower basis vector. The remaining lower vectors have no incoming
basis partner. The bases here live in the original domain and codomain, not in quotients.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(b), printed p. 159, for finite free integral chains. The formulation for
a monomorphism equipped with a Smith basis over a commutative ring is derived here. -/
lemma upperBasis_boundary (j : Fin m) : f (upperBasis f b j) = b.a j • b.bM (b.f j) := by
  have e := congrArg Subtype.val ((rangeEquiv f).apply_symm_apply (b.bN j))
  exact e.trans (b.snf j)

omit [Mono f] in
lemma coefficient_ne [Nontrivial R] (j : Fin m) : b.a j ≠ 0 := by
  intro h; have he := b.snf j
  rw [h, zero_smul] at he
  exact b.bN.ne_zero j (Subtype.ext he)

end ChainComplex.AdjacentBlocks
