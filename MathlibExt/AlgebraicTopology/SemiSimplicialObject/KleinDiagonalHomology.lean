/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.KleinDiagonalBoundary
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Integral homology and the mod-two top class of the diagonal Klein bottle -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function

namespace KleinDiagonal

variable (R : Type) [CommRing R]

def degree_zero : (chains R).homology 0 ≅ ModuleCat.of R R :=
  ((chains R).isoHomologyπ 1 0 (by simp) (edge_boundary R)).symm ≪≫
    (chains R).iCyclesIso 0 0 (by simp) ((chains R).shape _ _ (by simp)) ≪≫
    (Finsupp.uniqueLinearEquiv R R ()).toModuleIso

lemma degree_high (k : ℕ) : IsZero ((chains R).homology (k + 3)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (Cell (k + 3) →₀ R))

lemma degree_two : IsZero ((chains ℤ).homology 2) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [(chains ℤ).exactAt_iff' 3 2 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  change ∀ x : Triangle →₀ ℤ, ((chains ℤ).d 2 1) x = 0 → ∃ z, ((chains ℤ).d 3 2) z = x
  intro x hx; have h := normal_boundary ℤ x; rw [hx] at h
  erw [map_zero] at h
  have h₁ := congrArg Prod.fst h; have h₂ := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) h
  have z : faceCoordinates ℤ x = 0 := by
    apply Prod.ext
    · exact h₂.symm
    · change 0 = 2 * (faceCoordinates ℤ x).2 at h₁
      change (faceCoordinates ℤ x).2 = 0; omega
  have ex : x = 0 := (faceCoordinates ℤ).injective (z.trans (map_zero _).symm)
  exact ⟨0, by rw [ex]; exact map_zero _⟩

private def readEdge : (Edge →₀ ℤ) →ₗ[ℤ] ZMod 2 × ℤ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x ↦ (((edgeCoordinates ℤ x).1 : ZMod 2), (edgeCoordinates ℤ x).2.1)
    map_zero' := by simp
    map_add' := by intro x y; simp }

private lemma read_apply (x : Edge →₀ ℤ) : readEdge x =
    (((edgeCoordinates ℤ x).1 : ZMod 2), (edgeCoordinates ℤ x).2.1) := rfl

private lemma read_onto : Surjective readEdge := by
  rintro ⟨a, b⟩; refine ⟨(edgeCoordinates ℤ).symm (a.val, b, 0), ?_⟩
  rw [read_apply, LinearEquiv.apply_symm_apply]; simp

private lemma boundary_kernel : ((chains ℤ).d 2 1).hom.range = readEdge.ker := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    change readEdge (((chains ℤ).d 2 1) y) = 0
    erw [read_apply, normal_boundary]; ext <;> simp [show (2 : ZMod 2) = 0 by decide]
  · intro h; change readEdge x = 0 at h; erw [read_apply] at h
    have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (edgeCoordinates ℤ x).1 2).mp a
    let y := (faceCoordinates ℤ).symm ((edgeCoordinates ℤ x).2.2, t)
    refine ⟨y, (edgeCoordinates ℤ).injective ?_⟩
    change edgeCoordinates ℤ (((chains ℤ).d 2 1) y) = _
    rw [normal_boundary]; simp only [y, LinearEquiv.apply_symm_apply]
    exact Prod.ext ht.symm (Prod.ext b.symm rfl)

private abbrev edgeSc := (chains ℤ).sc' 2 1 0
private def edgeQuot : (chains ℤ).homology 1 ≅ ModuleCat.of ℤ ((Edge →₀ ℤ) ⧸ readEdge.ker) :=
  (chains ℤ).isoHomologyι 1 0 (by simp) (edge_boundary ℤ) ≪≫
    (chains ℤ).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫ edgeSc.moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEq _ _ boundary_kernel).toModuleIso

def degree_one : (chains ℤ).homology 1 ≅ ModuleCat.of ℤ (ZMod 2 × ℤ) :=
  edgeQuot ≪≫ (readEdge.quotKerEquivOfSurjective read_onto).toModuleIso

def edgeClass (x : Edge →₀ ℤ) : (chains ℤ).homology 1 :=
  ((chains ℤ).isoHomologyι 1 0 (by simp) (edge_boundary ℤ)).inv ((chains ℤ).pOpcycles 1 x)

lemma edgeClass_rep (x : Edge →₀ ℤ) : ∃ z : (chains ℤ).cycles 1,
    (chains ℤ).iCycles 1 z = x ∧ (chains ℤ).homologyπ 1 z = edgeClass x := by
  let e := (chains ℤ).iCyclesIso 1 0 (by simp) (edge_boundary ℤ)
  refine ⟨e.inv x, ModuleCat.hom_inv_apply e x, ?_⟩
  let u := (chains ℤ).isoHomologyι 1 0 (by simp) (edge_boundary ℤ)
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  change (chains ℤ).homologyι 1 ((chains ℤ).homologyπ 1 _) =
    ((chains ℤ).isoHomologyι 1 0 _ _).hom (((chains ℤ).isoHomologyι 1 0 _ _).inv _)
  rw [ModuleCat.hom_inv_apply]
  have h := ConcreteCategory.congr_hom ((chains ℤ).homology_π_ι 1) (e.inv x)
  change _ = (chains ℤ).pOpcycles 1 (e.hom (e.inv x)) at h
  exact h.trans (congrArg (fun t ↦ (chains ℤ).pOpcycles 1 t) (ModuleCat.hom_inv_apply e x))

lemma degree_one_apply (x : Edge →₀ ℤ) : degree_one.hom (edgeClass x) =
    (((x .a + x .c : ℤ) : ZMod 2), x .b + x .c) := by
  let e := (chains ℤ).isoHomologyι 1 0 (by simp) (edge_boundary ℤ)
  let f := (chains ℤ).opcyclesIsoSc' 2 1 0 (by simp) (by simp)
  change readEdge.quotKerEquivOfSurjective read_onto
    ((Submodule.quotEquivOfEq _ _ boundary_kernel)
      (edgeSc.moduleCatOpcyclesIso.hom (f.hom (e.hom (e.inv ((chains ℤ).pOpcycles 1 x)))))) = _
  rw [ModuleCat.hom_inv_apply]
  have h := ConcreteCategory.congr_hom ((chains ℤ).pOpcycles_opcyclesIsoSc'_hom
    2 1 0 (by simp) (by simp)) x
  change f.hom ((chains ℤ).pOpcycles 1 x) = edgeSc.pOpcycles x at h
  rw [h]; have t := ConcreteCategory.congr_hom edgeSc.pOpcycles_comp_moduleCatOpcyclesIso_hom x
  change edgeSc.moduleCatOpcyclesIso.hom (edgeSc.pOpcycles x) = Submodule.Quotient.mk x at t
  rw [t]; rfl

/-- **The vertical, horizontal and diagonal Klein loops have marked homology coordinates.**

Under the isomorphism from the integral degree-one homology to $\mathbb Z/2\times\mathbb Z$
that sends the class of $x_a a+x_b b+x_c c$ to $((x_a+x_c) \bmod 2,\ x_b+x_c)$, the vertical
loop $a$ represents $(1,0)$, the horizontal loop $b$ represents $(0,1)$ and the diagonal
$c$ represents $(1,1)$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma marked_edges : degree_one.hom (edgeClass (gen (k := 1) ℤ Edge.a)) = (1, 0) ∧
    degree_one.hom (edgeClass (gen (k := 1) ℤ Edge.b)) = (0, 1) ∧
    degree_one.hom (edgeClass (gen (k := 1) ℤ Edge.c)) = (1, 1) := by
  change degree_one.hom (edgeClass (Finsupp.single Edge.a (1 : ℤ))) = (1, 0) ∧
    degree_one.hom (edgeClass (Finsupp.single Edge.b (1 : ℤ))) = (0, 1) ∧
    degree_one.hom (edgeClass (Finsupp.single Edge.c (1 : ℤ))) = (1, 1)
  have eval (e : Edge) := degree_one_apply (Finsupp.single e (1 : ℤ))
  exact ⟨by simpa [gen, Finsupp.single_apply] using eval .a,
    by simpa [gen, Finsupp.single_apply] using eval .b,
    by simpa [gen, Finsupp.single_apply] using eval .c⟩

lemma diagonal_class : edgeClass (gen (k := 1) ℤ Edge.c) =
    edgeClass (gen (k := 1) ℤ Edge.a) + edgeClass (gen (k := 1) ℤ Edge.b) := by
  apply (ModuleCat.mono_iff_injective degree_one.hom).mp inferInstance
  obtain ⟨a, b, c⟩ := marked_edges; rw [map_add, a, b, c]; decide

lemma vertical_order_two : (2 : ℕ) • edgeClass (gen (k := 1) ℤ Edge.a) = 0 ∧
    edgeClass (gen (k := 1) ℤ Edge.a) ≠ 0 := by
  have h := marked_edges.1
  constructor
  · apply (ModuleCat.mono_iff_injective degree_one.hom).mp inferInstance
    rw [map_nsmul, map_zero, h]; decide
  · intro hz; rw [hz, map_zero] at h; exact (by decide : (0 : ZMod 2 × ℤ) ≠ (1, 0)) h

/-- **The two-triangle Klein bottle has one free and one order-two first homology generator.**

In the delta complex obtained by cutting the marked Klein square along its diagonal,
the integral simplicial homology is $\mathbb Z$ in degree zero and
$\mathbb Z/2\times\mathbb Z$ in degree one. All groups in degrees at least two vanish.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma simplicial_homology : Nonempty ((chains ℤ).homology 0 ≅ ModuleCat.of ℤ ℤ) ∧
    Nonempty ((chains ℤ).homology 1 ≅ ModuleCat.of ℤ (ZMod 2 × ℤ)) ∧
    ∀ k, IsZero ((chains ℤ).homology (k + 2)) :=
  ⟨⟨degree_zero ℤ⟩, ⟨degree_one⟩, fun k ↦ by cases k with
    | zero => exact degree_two
    | succ k => exact degree_high ℤ k⟩


local notation "𝔽" => ZMod 2
private abbrev topSc := (chains 𝔽).sc' 3 2 1

-- With no three - simplices, projection from cycles to second homology is an isomorphism.
private def topToKer : (chains 𝔽).homology 2 ≅ topSc.moduleCatLeftHomologyData.K :=
  ((chains 𝔽).isoHomologyπ 3 2 (by simp) (no_three_boundary 𝔽)).symm ≪≫
    (chains 𝔽).cyclesIsoSc' 3 2 1 (by simp) (by simp) ≪≫ topSc.moduleCatCyclesIso

lemma mod_two_cycle (x : Triangle →₀ 𝔽) : ((chains 𝔽).d 2 1) x = 0 ↔ x .upper = x .lower := by
  have e := normal_boundary 𝔽 x
  constructor
  · intro h; rw [h] at e; erw [map_zero] at e
    exact sub_eq_zero.mp (congrArg (fun v : 𝔽 × 𝔽 × 𝔽 ↦ v.2.2) e).symm
  · intro h; apply (edgeCoordinates 𝔽).injective
    erw [map_zero]; rw [e, face_coordinates, h]; simp [show (2 : 𝔽) = 0 by decide]

def bothTriangles : Triangle →₀ 𝔽 := Finsupp.single .upper 1 + Finsupp.single .lower 1

lemma both_coeff (t : Triangle) : bothTriangles t = 1 := by cases t <;> simp [bothTriangles]

private lemma both_cycle : ((chains 𝔽).d 2 1) bothTriangles = 0 :=
  (mod_two_cycle _).mpr ((both_coeff .upper).trans (both_coeff .lower).symm)

private def topEquiv : topSc.g.hom.ker ≃ₗ[𝔽] 𝔽 where
  toFun x := Finsupp.lapply (R := 𝔽) (M := 𝔽) Triangle.lower x.val
  invFun a := ⟨a • bothTriangles, by
    apply (mod_two_cycle _).mpr
    change a * bothTriangles .upper = a * bothTriangles .lower; rw [both_coeff, both_coeff]⟩
  left_inv x := by
    let f : Triangle →₀ 𝔽 := x.val
    apply Subtype.ext; apply Finsupp.ext; intro t
    change f .lower * bothTriangles t = f t
    erw [both_coeff, mul_one]; change Triangle at t; cases t
    · exact ((mod_two_cycle _).mp x.property).symm
    · rfl
  right_inv a := by change a * bothTriangles .lower = a; rw [both_coeff, mul_one]
  map_add' a b := rfl
  map_smul' a b := rfl

def degree_two_mod_two : (chains 𝔽).homology 2 ≅ ModuleCat.of 𝔽 𝔽 :=
  topToKer ≪≫ topEquiv.toModuleIso

private def topCycle : (chains 𝔽).cycles 2 :=
  ((chains 𝔽).cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv
    (topSc.moduleCatCyclesIso.inv ⟨bothTriangles, both_cycle⟩)

def modTwoClass : (chains 𝔽).homology 2 := (chains 𝔽).homologyπ 2 topCycle

lemma both_representative : ∃ z : (chains 𝔽).cycles 2, (chains 𝔽).iCycles 2 z = bothTriangles ∧
    (chains 𝔽).homologyπ 2 z = modTwoClass := by
  refine ⟨topCycle, ?_, rfl⟩
  let y : topSc.g.hom.ker := ⟨bothTriangles, both_cycle⟩
  have h := ConcreteCategory.congr_hom ((chains 𝔽).cyclesIsoSc'_inv_iCycles
    3 2 1 (by simp) (by simp)) (topSc.moduleCatCyclesIso.inv y)
  exact h.trans (ConcreteCategory.congr_hom topSc.moduleCatCyclesIso_inv_iCycles y)

/-- **Both triangles together generate the mod-two top homology of the Klein square.**

Give each of the two marked triangles coefficient one in $\mathbb Z/2$. The degree-two
isomorphism to $\mathbb Z/2$ sends the resulting homology class to one.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma both_generator : degree_two_mod_two.hom modTwoClass = 1 := by
  let y : topSc.g.hom.ker := ⟨bothTriangles, both_cycle⟩
  change topEquiv (topToKer.hom (topToKer.inv y)) = 1
  rw [ModuleCat.hom_inv_apply]; exact both_coeff .lower

end KleinDiagonal
