/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Coordinates
import Mathlib.Tactic

/-!
# The marked vertex and polygon classes
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularHomology.CrosscapSigns
variable {g : ℕ} (e : Fin g → Bool)
local notation "K" => complex e

private lemma vertex_closed (z : ℤ) : (K).d 0 0 z = 0 := by rw [(K).shape _ _ (by decide)]; rfl

def vertexClass : ℤ →ₗ[ℤ] (K).homology 0 :=
  (K).moduleCatHomologyClass (m := 0) (by simp) LinearMap.id (vertex_closed e)

lemma vertex_onto : Function.Surjective (vertexClass e) :=
  (K).moduleCatHomologyClass_surjective _ _ _ fun x _ => ⟨x, rfl⟩

lemma vertex_zero (z : ℤ) : vertexClass e z = 0 ↔ ∃ x, lower e x = z := by
  rw [vertexClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (show
    (ComplexShape.down ℕ).prev 0 = 1 by simp), d_succ e 0]; rfl

private lemma parity_kernel (a : Fin g) (ha : e a = true) (z : ℤ) :
    vertexClass e z = 0 ↔ (z : ZMod 2) = 0 := by
  rw [vertex_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨x, rfl⟩; exact ⟨-negTotal e x, (lower_apply e x).trans (by push_cast; ring)⟩
  · rintro ⟨t, rfl⟩; refine ⟨(-t) • edge a, ?_⟩
    rw [map_zsmul, lower_edge]; simp [sgn, unitSign, ha]; ring

def vertexParity (a : Fin g) (ha : e a = true) : (K).homology 0 ≃+ ZMod 2 :=
  commonQuotient (vertexClass e).toAddMonoidHom (Int.castAddHom (ZMod 2)) (vertex_onto e)
    ZMod.intCast_surjective (parity_kernel e a ha)

lemma vertexParity_read (a : Fin g) (ha : e a = true) (z : ℤ) :
    vertexParity e a ha (vertexClass e z) = (z : ZMod 2) := by
  unfold vertexParity
  exact commonQuotient_apply (vertexClass e).toAddMonoidHom (Int.castAddHom (ZMod 2)) _ _ _ z

def vertexIntegral (h : ∀ i, e i = false) : (K).homology 0 ≃+ ℤ :=
  (AddEquiv.ofBijective (vertexClass e).toAddMonoidHom ⟨(injective_iff_map_eq_zero _).mpr (by
    intro z hz; obtain ⟨x, hx⟩ := (vertex_zero e z).mp hz
    rw [← hx, lower_apply]; simp [negTotal, h]), vertex_onto e⟩).symm

private lemma top_closed (h : ∀ i, e i = true) (z : ℤ) : (K).d 2 1 z = 0 := by
  rw [d_succ e 1]; funext i; change upper e z i = 0; simp [upper_apply, h]

def polygonClass (h : ∀ i, e i = true) : ℤ →ₗ[ℤ] (K).homology 2 :=
  (K).moduleCatHomologyClass (m := 1) (by simp) LinearMap.id (top_closed e h)

/-- **The twisted polygon generates top homology exactly for the orientation character.**
If every crosscap reverses its integral fibre, the signed polygon gives an isomorphism
$\mathbb Z\cong H_2$ taking one to its fundamental cellular class. If at least one crosscap
preserves the fibre, $H_2=0$. In degree zero the vertex generates $\mathbb Z/2$ if a crosscap
reverses the fibre, and $\mathbb Z$ for the trivial character.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation system. The other characters and the
marked endpoint descriptions are derived here. -/
def fundamental (h : ∀ i, e i = true) : ℤ ≃+ (K).homology 2 :=
  AddEquiv.ofBijective (polygonClass e h).toAddMonoidHom ⟨(injective_iff_map_eq_zero _).mpr (by
    intro z hz; change polygonClass e h z = 0 at hz
    rw [polygonClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (show
      (ComplexShape.down ℕ).prev 2 = 3 by simp), d_succ e 2] at hz
    obtain ⟨_, hz⟩ := hz; exact hz.symm),
    (K).moduleCatHomologyClass_surjective _ _ _ fun x _ => ⟨x, rfl⟩⟩

lemma fundamental_read (h : ∀ i, e i = true) (z : ℤ) : fundamental e h z = polygonClass e h z := by
  rw [fundamental]; rfl

lemma no_top (i : Fin g) (hi : e i = false) : IsZero ((K).homology 2) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr; apply subsingleton_of_forall_eq 0; intro x
  obtain ⟨z, rfl⟩ := (K).moduleCat_homologyπ_surjective 2 x
  have h := (K).iCycles_d_apply 2 1 z; rw [d_succ e 1] at h
  have v := congrFun h i; change upper e ((K).iCycles 2 z) i = 0 at v; rw [upper_apply, hi] at v
  have h₀ : (K).iCycles 2 z = 0 := by change (_ : ℤ) = 0; change 2 * _ = (0 : ℤ) at v; omega
  rw [(K).moduleCat_iCycles_injective 2 (h₀.trans (map_zero _).symm), map_zero]

end CellularHomology.CrosscapSigns
