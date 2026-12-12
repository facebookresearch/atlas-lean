/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupAction.CanonicalOrbit.Category
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Isomorphisms of orbits and the Weyl group of a stabilizer
-/

@[expose] public noncomputable section
open CategoryTheory Subgroup
universe u
namespace CanonicalOrbit

variable {G : Type u} [Group G] {H K : Subgroup G}

lemma bundled_ext {f g : orbit H ⟶ orbit K} (e : f.hom (root H) = g.hom (root H)) : f = g :=
  (bundle (X := G ⧸ H) (Y := G ⧸ K)).symm.injective (hom_ext e)

lemma move_read (a : G) (ha) (x : G) : (decode (ofRep (H := H) (K := K) a ha)).hom (x : G ⧸ H) =
    ((x * a : G) : G ⧸ K) := decode_mk ..

private lemma mark_inj {Y : Type u} [MulAction G Y] (f : (G ⧸ H) →[G] Y) :
    Function.Injective f ↔ MulAction.stabilizer G (f (root H)) ≤ H := by
  constructor
  · intro inj t ht
    have e : f (t • root H) = f (root H) := (f.map_smul ..).trans ht
    have hh : t ∈ MulAction.stabilizer G (root H) := inj e
    simpa only [root, MulAction.stabilizer_quotient] using hh
  · intro le x y; induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
      intro h; apply QuotientGroup.eq.mpr; apply le
      change (a⁻¹ * b) • f (root H) = f (root H)
      rw [mul_smul, ← read_mk f b, ← h, read_mk f a, inv_smul_smul]

/-- **An orbit map is invertible exactly when conjugation identifies the stabilizers.**
An equivariant map $G/H\to G/K$ marked by $aK$ is bijective exactly when $h\in H$ is
equivalent to $a^{-1}ha\in K$ for all $h\in G$. Every such orbit map is surjective. A
one-sided inclusion of conjugate stabilizers suffices for a map but not for an inverse.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, first and second lemmas, printed p. 24, for the orbit-map formula and
normalizer criterion for automorphisms. The two-orbit criterion is derived here. -/
theorem bijective_rep (a : G) (ha) :
    let f := markEquiv.symm (ofRep (H := H) (K := K) a ha)
    Function.Surjective f ∧ (Function.Bijective f ↔ ∀ x, x ∈ H ↔ a⁻¹ * x * a ∈ K) := by
  let f := markEquiv.symm (ofRep (H := H) (K := K) a ha)
  have atRoot : f (root H) = (a : G ⧸ K) := (build_rep a 1 ha).trans (congrArg _ (one_mul a))
  have onto : Function.Surjective f := by
    intro y; induction y using QuotientGroup.induction_on with | H b =>
      exact ⟨((b * a⁻¹ : G) : G ⧸ H), (build_rep ..).trans (congrArg _ (inv_mul_cancel_right b a))⟩
  have stab (x : G) : x ∈ MulAction.stabilizer G (f (root H)) ↔ a⁻¹ * x * a ∈ K := by
    rw [atRoot]; change ((x * a : G) : G ⧸ K) = a ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  exact ⟨onto, ⟨fun h x => ⟨ha x, fun hx => (mark_inj f).mp h.1 ((stab x).mpr hx)⟩,
    fun h => ⟨(mark_inj f).mpr (fun x hx => (h x).mpr ((stab x).mp hx)), onto⟩⟩⟩

variable (H)
abbrev N := Subgroup.normalizer (H : Set G)
abbrev Weyl := N H ⧸ H.subgroupOf (N H)

private def rightInv (a : N H) : orbit H ⟶ orbit H :=
  decode (ofRep (a.val⁻¹) fun h hh => by
    simpa using (Subgroup.mem_normalizer_iff.mp a.property h).mp hh)

private lemma rightInv_mk (a : N H) (x : G) : (rightInv H a).hom (x : G ⧸ H) =
    ((x * a.val⁻¹ : G) : G ⧸ H) := move_read ..

private lemma rightInv_mul (a b : N H) : rightInv H b ≫ rightInv H a = rightInv H (a * b) := by
  apply bundled_ext
  change (rightInv H a).hom ((rightInv H b).hom ((1 : G) : G ⧸ H)) = _
  rw [rightInv_mk, rightInv_mk, rightInv_mk]
  simp only [one_mul, Subgroup.coe_mul, mul_inv_rev]; rfl

private lemma rightInv_one : rightInv H 1 = 𝟙 _ := by
  apply bundled_ext; change (rightInv H 1).hom ((1 : G) : G ⧸ H) = root H
  rw [rightInv_mk]
  simp only [OneMemClass.coe_one, inv_one, mul_one, root]; rfl

private def autHom : N H →* Aut (orbit H) where
  toFun a := .of { hom := rightInv H a, inv := rightInv H a⁻¹
                   hom_inv_id := by rw [rightInv_mul, inv_mul_cancel, rightInv_one]
                   inv_hom_id := by rw [rightInv_mul, mul_inv_cancel, rightInv_one] }
  map_one' := by apply Aut.ext; apply Iso.ext; exact rightInv_one H
  map_mul' a b := by apply Aut.ext; apply Iso.ext; exact (rightInv_mul H a b).symm

private lemma autKer : (autHom H).ker = H.subgroupOf (N H) := by
  ext a; change autHom H a = 1 ↔ a.val ∈ H
  have read : (rightInv H a).hom (root H) = ((a.val⁻¹ : G) : G ⧸ H) :=
    (rightInv_mk H a 1).trans (congrArg _ (one_mul _))
  constructor
  · intro h; have e := congrArg (fun f : Aut (orbit H) => f.asIso.hom.hom (root H)) h
    change (rightInv H a).hom (root H) = root H at e
    have eq : ((a.val⁻¹ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := read.symm.trans e
    simpa using QuotientGroup.eq.mp eq
  · intro h; apply Aut.ext; apply Iso.ext; apply bundled_ext
    change (rightInv H a).hom (root H) = root H
    exact read.trans (QuotientGroup.eq.mpr (by simpa using h))

private lemma autOnto : Function.Surjective (autHom H) := by
  intro f
  let m := decode.symm f.asIso.hom
  obtain ⟨a, ha, eq⟩ := exists_rep m
  have e : decode (ofRep a ha) = f.asIso.hom :=
    (congrArg decode eq).trans (decode.apply_symm_apply _)
  have inj : Function.Injective (markEquiv.symm (ofRep (H := H) (K := H) a ha)) := by
    intro x y h
    change (decode (ofRep a ha)).hom x = (decode (ofRep a ha)).hom y at h
    rw [e] at h
    have q (z : G ⧸ H) : f.asIso.inv.hom (f.asIso.hom.hom z) = z :=
      ConcreteCategory.congr_hom (congrArg Action.Hom.hom f.asIso.hom_inv_id) z
    exact (q x).symm.trans ((congrArg f.asIso.inv.hom h).trans (q y))
  have b := bijective_rep (H := H) (K := H) a ha
  let t : N H := ⟨a⁻¹, Subgroup.mem_normalizer_iff.mpr (by simpa using b.2.mp ⟨inj, b.1⟩)⟩
  refine ⟨t, Aut.ext (Iso.ext (bundled_ext ?_))⟩
  change (rightInv H t).hom (root H) = f.asIso.hom.hom (root H)
  rw [← e]; change (rightInv H t).hom ((1 : G) : G ⧸ H) = _
  erw [rightInv_mk, move_read]; simp only [t, inv_inv, one_mul]; rfl

/-- **Automorphisms of a canonical orbit form the normalizer quotient.** For any subgroup
$H$ of any group $G$, the group $N_G(H)/H$ is isomorphic to the equivariant automorphism group
of $G/H$. Group multiplication on automorphisms is ordinary function composition. With this
convention the normalizing element $a$ acts on cosets by $xH\mapsto xa^{-1}H$.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, first lemma, printed p. 24, for the automorphism group. The inverse convention
for composition is made explicit here. -/
@[no_expose] def weylEquiv : Weyl H ≃* Aut (orbit H) :=
  (QuotientGroup.quotientMulEquivOfEq (autKer H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (autHom H) (autOnto H))

lemma weyl_mk (a : N H) (x : G) : (weylEquiv H (QuotientGroup.mk a)).asIso.hom.hom (x : G ⧸ H) =
    ((x * a.val⁻¹ : G) : G ⧸ H) := by exact rightInv_mk H a x

end CanonicalOrbit
