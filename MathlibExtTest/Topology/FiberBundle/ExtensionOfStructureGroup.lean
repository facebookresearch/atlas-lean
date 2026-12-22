/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.ExtensionOfStructureGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

noncomputable section

open Topology TopologicalSpace MulOpposite Topology.PrincipalBundle

namespace PrincipalExtensionTest

private abbrev S := Equiv.Perm (Fin 3)
local instance : TopologicalSpace S := ⊥
local instance : DiscreteTopology S := ⟨rfl⟩
private abbrev K := S × Multiplicative ℝ
private abbrev Q := ℝ × K
private abbrev p : C(Q, ℝ) := ⟨Prod.fst, continuous_fst⟩
private abbrev φ : K →ₜ* K := (ContinuousMonoidHom.fst S (Multiplicative ℝ)).prod 1

local instance : MulAction Kᵐᵒᵖ Q where
  smul k z := (z.1, z.2 * k.unop)
  one_smul := by rintro ⟨x, a⟩; exact Prod.ext rfl (mul_one a)
  mul_smul := by rintro k l ⟨x, a⟩; exact Prod.ext rfl (mul_assoc a l.unop k.unop).symm

local instance : ContinuousSMul Kᵐᵒᵖ Q where
  continuous_smul := continuous_snd.fst.prodMk (continuous_snd.snd.mul
    (continuous_unop.comp continuous_fst))

private abbrev U : Opens ℝ := ⊤
private def trivialization : (p ⁻¹' (U : Set ℝ)) ≃ₜ U × K where
  toFun z := (⟨z.val.1, trivial⟩, z.val.2)
  invFun w := ⟨(w.1.val, w.2), trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private lemma base (z : p ⁻¹' (U : Set ℝ)) : ((trivialization z).1 : ℝ) = p z := rfl
private lemma equivariant (k : K) (z z' : p ⁻¹' (U : Set ℝ)) (h : z'.val = op k • z.val) :
    (trivialization z').2 = (trivialization z).2 * k := congrArg Prod.snd h
private lemma principal : HasPrincipalCharts K p :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨U, trivial, trivialization, base, equivariant⟩⟩

example : HasPrincipalCharts K (projection φ principal) := hasPrincipalCharts_projection φ principal

-- The real factor in the old group is in the kernel, so distinct points of a fiber can
-- become equal at the marked representative [q,1].
example : classOf φ ((0, (1, Multiplicative.ofAdd 7)) : Q) 1 = classOf φ ((0, 1) : Q) 1 := by
  symm
  apply (classOf_one_eq_iff φ _ _).mpr
  exact ⟨(1, Multiplicative.ofAdd 7), rfl, by change (0, 1 * _) = _; rw [one_mul]; rfl⟩

private def a : K := (Equiv.swap 0 1, 1)
private def b : K := (Equiv.swap 1 2, 1)
private lemma noncommutes : a * b ≠ b * a := by
  intro h
  have h₀ := congrArg (fun k : K ↦ k.1 0) h
  exact (by decide : (1 : Fin 3) ≠ 2) h₀

-- An extended chart distinguishes the ordered product ab from ba above the same basepoint.
example : classOf φ ((0, a) : Q) b ≠ classOf φ ((0, b) : Q) a := by
  obtain ⟨c, hc⟩ := exists_extensionChart φ principal U trivialization base equivariant
  intro h
  let u : p ⁻¹' (U : Set ℝ) := ⟨(0, a), trivial⟩
  let v : p ⁻¹' (U : Set ℝ) := ⟨(0, b), trivial⟩
  have huv : (⟨classOf φ u.val b, by rw [Set.mem_preimage, projection_classOf]; trivial⟩ :
      (projection φ principal) ⁻¹' (U : Set ℝ)) = ⟨classOf φ v.val a, by
        rw [Set.mem_preimage, projection_classOf]; trivial⟩ := Subtype.ext h
  exact noncommutes (congrArg Prod.snd ((hc u b).symm.trans ((congrArg c huv).trans (hc v a))))

-- Right action can reach a target coordinate outside the image of the group homomorphism.
example (t : ℝ) : op ((1, Multiplicative.ofAdd t) : K) • classOf φ ((0, 1) : Q) 1 =
    classOf φ ((0, 1) : Q) (1, Multiplicative.ofAdd t) := by rw [classOf_smul, one_mul]


-- The homomorphism here misses every element with nonzero real coordinate, even though
-- right translation by each of them is defined on the extended bundle.
example : ¬ Function.Surjective φ := by
  intro h
  obtain ⟨k, hk⟩ := h (1, Multiplicative.ofAdd (7 : ℝ))
  have hh := congrArg (fun z : K ↦ Multiplicative.toAdd z.2) hk
  change (0 : ℝ) = 7 at hh
  norm_num at hh

-- Extend an actual coordinate map into the noncommutative regular right G-space. Uniqueness
-- specifies its value on all [q,g], not just on the marked [q,1].
example : ∃ F : C(Contracted φ Q, K), ∀ (x : ℝ) (k g : K),
    F (classOf φ (x, k) g) = φ k * g := by
  let f : C(Q, K) := ⟨fun z ↦ φ z.2, φ.continuous.comp continuous_snd⟩
  obtain ⟨F, hF, _⟩ := existsUnique_equivariantExtension φ f (by
    intro q k
    exact φ.map_mul q.2 k)
  refine ⟨F, fun x k g ↦ ?_⟩
  have hg := hF.2 g (classOf φ ((x, k) : Q) 1)
  rw [classOf_smul, one_mul, hF.1] at hg
  exact hg

end PrincipalExtensionTest
