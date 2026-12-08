/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import MathlibExt.GroupTheory.SchurWeyl
public import MathlibExt.RepresentationTheory.KroneckerCoefficient

@[expose] public noncomputable section

namespace CharacterTheory.KroneckerCoefficientsWanted

open Representation TabloidSpecht
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory
open scoped TensorProduct BigOperators Nat

/-- The Schur module `V_α(V) = Hom_{S_N}([α], V^{⊗N})`. -/
abbrev SchurSpace (V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) :=
  (relabel α eα).IntertwiningMap (symAction ℂ V N)

local instance (V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) : AddCommGroup (SchurSpace V eα) :=
  Module.addCommMonoidToAddCommGroup ℂ

def tensorPowerIntertwiner (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (N : ℕ) (g : (Module.End ℂ V)ˣ) :
    IntertwiningMap (symAction ℂ V N) (symAction ℂ V N) where
  toLinearMap := glAction ℂ V N g
  isIntertwining' p := by
    let : Invertible (N.factorial : ℂ) :=
      invertibleOfNonzero (by exact_mod_cast Nat.factorial_ne_zero N)
    have hg : glAction ℂ V N g ∈
        Subalgebra.centralizer ℂ (Set.range (symAction ℂ V N)) := by
      rw [← glAction_range_eq_centralizer_symAction]
      exact Algebra.subset_adjoin ⟨g, rfl⟩
    rw [Subalgebra.mem_centralizer_iff] at hg
    exact (hg _ ⟨p, rfl⟩).symm

/-- The general linear action on the Schur module, by postcomposition with `g^{⊗N}`. -/
def schurAction (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : ℕ} {α : YoungDiagram} (eα : Fin N ≃ Cell α) :
    Representation ℂ (Module.End ℂ V)ˣ (SchurSpace V eα) where
  toFun g := IntertwiningMap.llcomp _ _ _ (tensorPowerIntertwiner V N g)
  map_one' := by ext f v; simp [IntertwiningMap.llcomp, tensorPowerIntertwiner]
  map_mul' g h := by
    ext f v
    simp [IntertwiningMap.llcomp, tensorPowerIntertwiner, map_mul]

/-- The tensor product homomorphism `GL(V) × GL(W) → GL(V ⊗ W)`. -/
def tensorGL (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    (Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ →* (Module.End ℂ (V ⊗[ℂ] W))ˣ where
  toFun g :=
    { val := TensorProduct.map (g.1 : Module.End ℂ V) (g.2 : Module.End ℂ W)
      inv := TensorProduct.map (↑g.1⁻¹ : Module.End ℂ V) (↑g.2⁻¹ : Module.End ℂ W)
      val_inv := by rw [← TensorProduct.map_mul]; simp
      inv_val := by rw [← TensorProduct.map_mul]; simp }
  map_one' := by apply Units.ext; simp
  map_mul' g h := by apply Units.ext; simp [TensorProduct.map_mul]

/-- The external tensor product `V_α(V) ⊗ V_μ(W)` of the two Schur representations. -/
def schurProduct (V W : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {N : ℕ} {α μ : YoungDiagram} (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ) :
    Representation ℂ ((Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ)
      (SchurSpace V eα ⊗[ℂ] SchurSpace W eμ) :=
  Representation.tprod
    ((schurAction V eα).comp (MonoidHom.fst (Module.End ℂ V)ˣ (Module.End ℂ W)ˣ))
    ((schurAction W eμ).comp (MonoidHom.snd (Module.End ℂ V)ˣ (Module.End ℂ W)ˣ))

/-- Restriction of `V_ν(V ⊗ W)` along the tensor product homomorphism. -/
def schurRestriction (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {N : ℕ} {ν : YoungDiagram} (eν : Fin N ≃ Cell ν) :
    Representation ℂ ((Module.End ℂ V)ˣ × (Module.End ℂ W)ˣ)
      (SchurSpace (V ⊗[ℂ] W) eν) :=
  (schurAction (V ⊗[ℂ] W) eν).comp (tensorGL V W)

/-- **Kronecker coefficients of the symmetric group.** For partitions `α`, `μ`, `ν` of `N`,
`g(α, μ, ν)` is the multiplicity of the irreducible Specht representation `[ν]` in `[α] ⊗ [μ]`, and
its complex cast is the average of the product of the three characters. The three complex Specht
representations are irreducible. Let ℓ count rows. For natural numbers a,b with ℓ(α) ≤ a, ℓ(μ) ≤ b
and ℓ(ν) ≤ ab, the external tensor product V_α(ℂ^a) ⊗ V_μ(ℂ^b) is irreducible for GL_a × GL_b, and
its multiplicity in the restriction of V_ν(ℂ^a ⊗ ℂ^b) along (g,h) ↦ g ⊗ h is g(α,μ,ν). The height
bounds express the standard indexing condition for irreducible polynomial `GL_r` representations;
height is `colLen 0`. The labeling equivalences express that all three partitions have size `N`.

Sources: P. Bürgisser, C. Ikenmeyer, G. Panova, *No occurrence obstructions in geometric
complexity theory*, J. Amer. Math. Soc. 32 (2019), 163–193, §1, arXiv:1604.06431;
C. Ikenmeyer, K. D. Mulmuley, M. Walter, *On vanishing of Kronecker coefficients*,
Comput. Complexity 26 (2017), 949–992, arXiv:1507.02955;
C. Ikenmeyer, G. Panova, *Rectangular Kronecker coefficients and plethysms in geometric
complexity theory*, Adv. Math. 319 (2017), 40–66. -/
public theorem_wanted kronecker_coefficients {N : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ) (eν : Fin N ≃ Cell ν) :
    (relabel α eα).IsIrreducible ∧ (relabel μ eμ).IsIrreducible ∧
    ∃ hν : (relabel ν eν).IsIrreducible,
      letI := hν
      kroneckerCoefficient eα eμ eν =
        irrepMultiplicity (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)) ∧
      ((kroneckerCoefficient eα eμ eν : ℂ) =
        ((N ! : ℕ) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin N),
          (relabel α eα).character p * (relabel μ eμ).character p *
            (relabel ν eν).character p) ∧
      ∀ (a b : ℕ), α.colLen 0 ≤ a → μ.colLen 0 ≤ b → ν.colLen 0 ≤ a * b →
        ∃ hαμ : (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ).IsIrreducible,
          letI := hαμ
          kroneckerCoefficient eα eμ eν =
            irrepMultiplicity (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ)
              (schurRestriction (Fin a → ℂ) (Fin b → ℂ) eν)

end CharacterTheory.KroneckerCoefficientsWanted

end
