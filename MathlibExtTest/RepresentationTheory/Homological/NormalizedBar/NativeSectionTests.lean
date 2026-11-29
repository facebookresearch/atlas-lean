/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

import MathlibExt.RepresentationTheory.Homological.NormalizedBar.NativeBar
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
meta import Mathlib.Tactic.FinCases

/-!
# The actual normalized bar section over the Klein four group

The degree-one corrected section sends `[g]_u` to `[g]_u - [1]_u`, and its projection
recovers the nonzero input. The raw section omits this correction. In degree two its
bar boundary on `[g|g]` has coefficient minus one at the degenerate identity tuple,
which is killed by the normalized projection. This gives an actual failure of the
raw chain equation, while the native section satisfies it.
-/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial MonoidAlgebra

namespace Rep.NormalizedBar.NativeSectionTests

private abbrev G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
private def g : G := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
private def h : G := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
private lemma g_ne_one : g ≠ 1 := by decide
private lemma g_squared : g * g = 1 := by decide

private abbrev S := standardSimplicial ℤ G
private abbrev Q := complex ℤ G
private abbrev B := Rep.barComplex ℤ G

private def oneTuple : Tuple G 1 := ⟨![g], by intro i; fin_cases i; exact g_ne_one⟩
private def twoTuple : Tuple G 2 :=
  ⟨![g, g], by intro i; fin_cases i <;> exact g_ne_one⟩

private def z1 (u : G) : (Q.X 1).V :=
  Finsupp.single oneTuple (MonoidAlgebra.single u (1 : ℤ))
private def z2 : (Q.X 2).V :=
  Finsupp.single twoTuple (MonoidAlgebra.single (1 : G) (1 : ℤ))
private def raw1 (u : G) : (B.X 1).V :=
  Finsupp.single ![g] (MonoidAlgebra.single u (1 : ℤ))
private def identity1 (u : G) : (B.X 1).V :=
  Finsupp.single (fun _ : Fin 1 => (1 : G)) (MonoidAlgebra.single u (1 : ℤ))
private def raw2 : (B.X 2).V :=
  Finsupp.single ![g, g] (MonoidAlgebra.single (1 : G) (1 : ℤ))

private def coefficient (x : (B.X 1).V) (a : Fin 1 → G) (u : G) : ℤ :=
  (show (Fin 1 → G) →₀ MonoidAlgebra ℤ G from x) a u

private lemma tuple_ne_identity : (![g] : Fin 1 → G) ≠ (fun _ => 1) := by
  intro hh
  exact g_ne_one (congrFun hh 0)

private lemma raw_inclusion_one (u : G) : (rawInclusion ℤ G 1).hom (z1 u) = raw1 u :=
  rawInclusion_single_single ℤ G 1 oneTuple u 1

private lemma raw_inclusion_two : (rawInclusion ℤ G 2).hom z2 = raw2 :=
  rawInclusion_single_single ℤ G 2 twoTuple 1 1

private def vertices (u : G) : Fin 2 → G := ![u, u * g]
private def vertex (u : G) : Fin 1 → G := ![u]
private def repeated (u : G) : Fin 2 → G := ![u, u]

private lemma standard_raw_one (u : G) :
    (standardRawInclusion ℤ G 1).hom (z1 u) = standardSymbol ℤ G 1 (vertices u) 1 := by
  change (basisIso ℤ G 1).inv.hom ((rawInclusion ℤ G 1).hom (z1 u)) = _
  rw [raw_inclusion_one]
  change (basisIso ℤ G 1).inv.hom
    (Finsupp.single ![g] (MonoidAlgebra.single u (1 : ℤ))) = _
  rw [basisIso_inv_single_single]
  have hp : u • Fin.partialProd (![g] : Fin 1 → G) = vertices u := by
    funext i
    fin_cases i <;> simp [vertices, Fin.partialProd_zero, Fin.partialProd_succ]
  rw [hp]

private lemma delta_one (u : G) :
    (S.δ (1 : Fin 2)).hom (standardSymbol ℤ G 1 (vertices u) 1) =
      standardSymbol ℤ G 0 (vertex u) 1 := by
  let d : ℤ[Fin 2 → G] →ₗ[ℤ] ℤ[Fin 1 → G] := (S.δ (1 : Fin 2)).hom.toLinearMap
  have hd : d = MonoidAlgebra.mapDomainLinearMap ℤ ℤ
      (fun a : Fin 2 → G => a ∘ (1 : Fin 2).succAbove) := rfl
  change d (MonoidAlgebra.single (vertices u) 1) = MonoidAlgebra.single (vertex u) 1
  rw [hd, MonoidAlgebra.mapDomainLinearMap_single]
  congr 1
  funext i
  fin_cases i
  rfl

private lemma projector_one : (projector ℤ G).f 1 =
    𝟙 (S.obj (op ⦋1⦌)) - (S.δ (1 : Fin 2) ≫ S.σ (0 : Fin 1)) := by
  have hv : AlgebraicTopology.DoldKan.HigherFacesVanish (n := 0) (X := S) 0
      (𝟙 (S.obj (op ⦋1⦌))) := by
    intro j hj
    fin_cases j
    exact False.elim ((by decide : ¬ (1 : ℕ) ≤ 0) hj)
  have hh : (AlgebraicTopology.DoldKan.Hσ (X := S) 0).f 1 =
      -(S.δ (1 : Fin 2) ≫ S.σ (0 : Fin 1)) := by
    simpa only [Category.id_comp, Preadditive.neg_comp] using
      hv.comp_Hσ_eq (a := 0) rfl
  change (AlgebraicTopology.DoldKan.PInfty (X := S)).f 1 = _
  rw [AlgebraicTopology.DoldKan.PInfty_f (X := S) 1]
  have hp : (AlgebraicTopology.DoldKan.P (X := S) 1).f 1 =
      𝟙 (S.obj (op ⦋1⦌)) + (AlgebraicTopology.DoldKan.Hσ (X := S) 0).f 1 := by
    rw [AlgebraicTopology.DoldKan.P_succ (X := S) 0, AlgebraicTopology.DoldKan.P_zero,
      HomologicalComplex.comp_f, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
      Category.id_comp]
  rw [hp, hh, sub_eq_add_neg]

private lemma rep_sub_apply {A D : Rep ℤ G} (f g : A ⟶ D) (a : A.V) :
    (f - g).hom a = f.hom a - g.hom a := rfl

private lemma projector_value (u : G) :
    ((projector ℤ G).f 1).hom (standardSymbol ℤ G 1 (vertices u) 1) =
      standardSymbol ℤ G 1 (vertices u) 1 - standardSymbol ℤ G 1 (repeated u) 1 := by
  have hr : vertex u ∘ (0 : Fin 1).predAbove = repeated u := by
    funext i
    fin_cases i <;> rfl
  rw [projector_one, rep_sub_apply]
  simp only [Rep.hom_id, Representation.IntertwiningMap.id_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [delta_one, standard_sigma_single, hr]

private lemma native_to_standard (u : G) :
    ((Rep.barComplex.isoStandardComplex ℤ G).hom.f 1).hom
        (((nativeInclusion ℤ G).f 1).hom (z1 u)) =
      standardSymbol ℤ G 1 (vertices u) 1 - standardSymbol ℤ G 1 (repeated u) 1 := by
  let e : B ≅ standardComplex ℤ G := Rep.barComplex.isoStandardComplex ℤ G
  have he : nativeInclusion ℤ G ≫ e.hom = inclusion ℤ G := by
    change (inclusion ℤ G ≫ e.inv) ≫ e.hom = inclusion ℤ G
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hf := HomologicalComplex.congr_hom he 1
  have hx := congrArg (fun f : Q.X 1 ⟶ (standardComplex ℤ G).X 1 => f.hom (z1 u)) hf
  have hc : (e.hom.f 1).hom (((nativeInclusion ℤ G).f 1).hom (z1 u)) =
      ((inclusion ℤ G).f 1).hom (z1 u) := by
    simpa only [HomologicalComplex.comp_f, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply] using hx
  calc
    _ = ((inclusion ℤ G).f 1).hom (z1 u) := hc
    _ = ((projector ℤ G).f 1).hom ((standardRawInclusion ℤ G 1).hom (z1 u)) := by
      rw [inclusion_f]
      rfl
    _ = _ := by rw [standard_raw_one, projector_value]

private lemma native_one_value (u : G) :
    ((nativeInclusion ℤ G).f 1).hom (z1 u) = raw1 u - identity1 u := by
  have hstd := congrArg (basisIso ℤ G 1).hom.hom (native_to_standard u)
  have hc := congrArg (fun f : fullDegree ℤ G 1 ⟶ fullDegree ℤ G 1 =>
      f.hom (((nativeInclusion ℤ G).f 1).hom (z1 u)))
    (nativeBarToStandard_comp_basisIso ℤ G 1)
  have hleft : (basisIso ℤ G 1).hom.hom
      (((Rep.barComplex.isoStandardComplex ℤ G).hom.f 1).hom
        (((nativeInclusion ℤ G).f 1).hom (z1 u))) =
      ((nativeInclusion ℤ G).f 1).hom (z1 u) := by
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply] using hc
  rw [hleft, map_sub, basisIso_hom_single, basisIso_hom_single] at hstd
  have hvertices : (fun i : Fin 1 =>
      ((vertices u) i.castSucc)⁻¹ * (vertices u) i.succ) = ![g] := by
    funext i
    fin_cases i
    simp [vertices]
  have hrepeated : (fun i : Fin 1 =>
      ((repeated u) i.castSucc)⁻¹ * (repeated u) i.succ) = (fun _ => 1) := by
    funext i
    fin_cases i
    simp [repeated]
  simpa only [hvertices, hrepeated, vertices, repeated, raw1, identity1] using hstd

example : ((nativeInclusion ℤ G).f 1).hom (z1 h) = raw1 h - identity1 h := native_one_value h

example : coefficient (((nativeInclusion ℤ G).f 1).hom (z1 h)) (fun _ => 1) h = -1 := by
  rw [native_one_value]
  simp [coefficient, raw1, identity1, tuple_ne_identity, Ne.symm tuple_ne_identity]

example : coefficient ((rawInclusion ℤ G 1).hom (z1 h)) (fun _ => 1) h = 0 := by
  rw [raw_inclusion_one]
  simp [coefficient, raw1, tuple_ne_identity, Ne.symm tuple_ne_identity]

example : (nativeInclusion ℤ G).f 1 ≠ rawInclusion ℤ G 1 := by
  intro hh
  have hx := congrArg (fun f : Q.X 1 ⟶ B.X 1 => coefficient (f.hom (z1 h)) (fun _ => 1) h) hh
  rw [native_one_value, raw_inclusion_one] at hx
  have hbad : (-1 : ℤ) = 0 := by
    simpa [coefficient, raw1, identity1, tuple_ne_identity, Ne.symm tuple_ne_identity] using hx
  exact (by decide : (-1 : ℤ) ≠ 0) hbad

private lemma projection_one (u : G) : ((nativeProjection ℤ G).f 1).hom (raw1 u) = z1 u := by
  rw [nativeProjection_f]
  have hh := rawProjection_single_single ℤ G 1 ![g] u 1
  rw [dite_eq_left oneTuple.property] at hh
  exact hh

private lemma projection_two : ((nativeProjection ℤ G).f 2).hom raw2 = z2 := by
  rw [nativeProjection_f]
  have hh := rawProjection_single_single ℤ G 2 ![g, g] 1 1
  rw [dite_eq_left twoTuple.property] at hh
  exact hh

private lemma projection_identity (u : G) (r : ℤ) :
    ((nativeProjection ℤ G).f 1).hom
      (Finsupp.single (fun _ : Fin 1 => (1 : G)) (MonoidAlgebra.single u r)) = 0 := by
  rw [nativeProjection_f]
  have hd : ¬ IsNondegenerate G (fun _ : Fin 1 => (1 : G)) := fun hh => hh 0 rfl
  have hh := rawProjection_single_single ℤ G 1 (fun _ => 1) u r
  rw [dite_eq_right hd] at hh
  exact hh

example : ((nativeProjection ℤ G).f 1).hom
    (((nativeInclusion ℤ G).f 1).hom (z1 h)) = z1 h := by
  have hx := congrArg (fun f : Q ⟶ Q => (f.f 1).hom (z1 h))
    (nativeInclusion_comp_nativeProjection ℤ G)
  simpa only [HomologicalComplex.comp_f, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, HomologicalComplex.id_f,
    Rep.hom_id, Representation.IntertwiningMap.id_apply] using hx

private lemma raw_boundary_two : (B.d 2 1).hom raw2 =
    raw1 g + Finsupp.single (fun _ : Fin 1 => (1 : G))
      (MonoidAlgebra.single (1 : G) (-1 : ℤ)) + raw1 1 := by
  rw [Rep.barComplex.d_def]
  have hd := Rep.barComplex.d_single (k := ℤ) (G := G) (n := 1) (![g, g] : Fin 2 → G)
  rw [Fin.sum_univ_two] at hd
  have hfirst : (fun i : Fin 1 => (![g, g] : Fin 2 → G) i.succ) = ![g] := by
    funext i
    fin_cases i
    rfl
  have hzero : (0 : Fin 2).contractNth (· * ·) (![g, g] : Fin 2 → G) =
      (fun _ : Fin 1 => (1 : G)) := by
    funext i
    fin_cases i
    change g * g = 1
    exact g_squared
  have hone : (1 : Fin 2).contractNth (· * ·) (![g, g] : Fin 2 → G) = ![g] := by
    funext i
    fin_cases i
    rfl
  have hs0 : (-1 : ℤ) ^ ((0 : Fin 2).val + 1) = -1 := rfl
  have hs1 : (-1 : ℤ) ^ ((1 : Fin 2).val + 1) = 1 := by decide
  rw [hfirst, hzero, hone, hs0, hs1] at hd
  simpa only [raw2, raw1, add_assoc] using hd

private lemma normalized_boundary_two : (Q.d 2 1).hom z2 = z1 g + z1 1 := by
  have hc := congrArg (fun f : B.X 2 ⟶ Q.X 1 => f.hom raw2)
    ((nativeProjection ℤ G).comm 2 1)
  have hvalue : (Q.d 2 1).hom (((nativeProjection ℤ G).f 2).hom raw2) =
      ((nativeProjection ℤ G).f 1).hom ((B.d 2 1).hom raw2) := by
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using hc
  rw [projection_two, raw_boundary_two, map_add, map_add,
    projection_one, projection_identity, projection_one, add_zero] at hvalue
  exact hvalue

private lemma raw_boundary_identity_coefficient : coefficient
    ((B.d 2 1).hom ((rawInclusion ℤ G 2).hom z2)) (fun _ => 1) 1 = -1 := by
  rw [raw_inclusion_two, raw_boundary_two]
  simp [coefficient, raw1, tuple_ne_identity, Ne.symm tuple_ne_identity]

private lemma raw_normalized_boundary_identity_coefficient : coefficient
    ((rawInclusion ℤ G 1).hom ((Q.d 2 1).hom z2)) (fun _ => 1) 1 = 0 := by
  rw [normalized_boundary_two, map_add, raw_inclusion_one, raw_inclusion_one]
  simp [coefficient, raw1, tuple_ne_identity, Ne.symm tuple_ne_identity]

example : coefficient ((B.d 2 1).hom ((rawInclusion ℤ G 2).hom z2))
    (fun _ => 1) 1 = -1 := raw_boundary_identity_coefficient

example : coefficient ((rawInclusion ℤ G 1).hom ((Q.d 2 1).hom z2))
    (fun _ => 1) 1 = 0 := raw_normalized_boundary_identity_coefficient

private lemma native_normalized_boundary_identity_coefficient : coefficient
    (((nativeInclusion ℤ G).f 1).hom ((Q.d 2 1).hom z2)) (fun _ => 1) 1 = -1 := by
  rw [normalized_boundary_two, map_add, native_one_value, native_one_value]
  simp [coefficient, raw1, identity1, tuple_ne_identity, Ne.symm tuple_ne_identity,
    g_ne_one, Ne.symm g_ne_one]

example : coefficient (((nativeInclusion ℤ G).f 1).hom ((Q.d 2 1).hom z2))
    (fun _ => 1) 1 = -1 := native_normalized_boundary_identity_coefficient

example : coefficient ((B.d 2 1).hom (((nativeInclusion ℤ G).f 2).hom z2))
    (fun _ => 1) 1 = -1 := by
  have hc := congrArg (fun f : Q.X 2 ⟶ B.X 1 => coefficient (f.hom z2) (fun _ => 1) 1)
    ((nativeInclusion ℤ G).comm 2 1)
  simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    native_normalized_boundary_identity_coefficient] using hc

example : (rawInclusion ℤ G 2) ≫ B.d 2 1 ≠ Q.d 2 1 ≫ rawInclusion ℤ G 1 := by
  intro hh
  have hx := congrArg (fun f : Q.X 2 ⟶ B.X 1 => coefficient (f.hom z2) (fun _ => 1) 1) hh
  have hbad : (-1 : ℤ) = 0 := by
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      raw_boundary_identity_coefficient, raw_normalized_boundary_identity_coefficient] using hx
  exact (by decide : (-1 : ℤ) ≠ 0) hbad

example : (nativeInclusion ℤ G).f 2 ≫ B.d 2 1 = Q.d 2 1 ≫ (nativeInclusion ℤ G).f 1 :=
  (nativeInclusion ℤ G).comm 2 1

end Rep.NormalizedBar.NativeSectionTests
