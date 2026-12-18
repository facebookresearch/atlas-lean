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

private abbrev rawSection (n : ℕ) : Q.X n ⟶ B.X n := by
  change degree ℤ G n ⟶ fullDegree ℤ G n
  exact rawInclusion ℤ G n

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

private def readCoefficient (a : Fin 1 → G) (u : G) : (B.X 1).V →+ ℤ where
  toFun x := ((show (Fin 1 → G) →₀ MonoidAlgebra ℤ G from x) a).coeff u
  map_zero' := rfl
  map_add' _ _ := rfl

private def coefficient (x : (B.X 1).V) (a : Fin 1 → G) (u : G) : ℤ :=
  readCoefficient a u x

private lemma coefficient_add (x y : (B.X 1).V) (a : Fin 1 → G) (u : G) :
    coefficient (x + y) a u = coefficient x a u + coefficient y a u :=
  (readCoefficient a u).map_add x y

private lemma coefficient_sub (x y : (B.X 1).V) (a : Fin 1 → G) (u : G) :
    coefficient (x - y) a u = coefficient x a u - coefficient y a u :=
  map_sub (readCoefficient a u) x y

private lemma tuple_ne_identity : (![g] : Fin 1 → G) ≠ (fun _ => 1) := by
  intro hh
  exact g_ne_one (congrFun hh 0)

private lemma raw_inclusion_one (u : G) : (rawSection 1).hom (z1 u) = raw1 u :=
  rawInclusion_single_single ℤ G 1 oneTuple u 1

private lemma raw_inclusion_two : (rawSection 2).hom z2 = raw2 :=
  rawInclusion_single_single ℤ G 2 twoTuple 1 1

private def vertices (u : G) : Fin 2 → G := ![u, u * g]
private def vertex (u : G) : Fin 1 → G := ![u]
private def repeated (u : G) : Fin 2 → G := ![u, u]

private lemma standard_raw_one (u : G) :
    (standardRawInclusion ℤ G 1).hom (z1 u) = standardSymbol ℤ G 1 (vertices u) 1 := by
  change (basisIso ℤ G 1).inv.hom ((rawSection 1).hom (z1 u)) = _
  rw [raw_inclusion_one]
  change (basisIso ℤ G 1).inv.hom
    (Finsupp.single ![g] (MonoidAlgebra.single u (1 : ℤ))) = _
  rw [basisIso_inv_single_single]
  have hp1 : Fin.partialProd (![g] : Fin 1 → G) (1 : Fin 2) = g := by
    have hprod := Fin.partialProd_succ (![g] : Fin 1 → G) (0 : Fin 1)
    have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hzero : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hvalue : (![g] : Fin 1 → G) (0 : Fin 1) = g := rfl
    rw [hsucc, hzero, Fin.partialProd_zero, hvalue, one_mul] at hprod
    exact hprod
  have hp : u • Fin.partialProd (![g] : Fin 1 → G) = vertices u := by
    funext i
    fin_cases i
    · simp [vertices, Fin.partialProd_zero]
    · simp [vertices, hp1]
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
  let C := AlgebraicTopology.AlternatingFaceMapComplex.obj S
  let d : C.X 1 ⟶ C.X 1 := S.δ (1 : Fin 2) ≫ S.σ (0 : Fin 1)
  have hv : AlgebraicTopology.DoldKan.HigherFacesVanish (n := 0) (X := S) 0
      (𝟙 (S.obj (op ⦋1⦌))) := by
    intro j hj
    fin_cases j
    exact False.elim ((by decide : ¬ (1 : ℕ) ≤ 0) hj)
  have hh : (AlgebraicTopology.DoldKan.Hσ (X := S) 0).f 1 = -d := by
    simpa only [d, Category.id_comp, Preadditive.neg_comp] using!
      hv.comp_Hσ_eq (a := 0) rfl
  change (AlgebraicTopology.DoldKan.PInfty (X := S)).f 1 = _
  rw [AlgebraicTopology.DoldKan.PInfty_f (X := S) 1]
  have hp : (AlgebraicTopology.DoldKan.P (X := S) 1).f 1 =
      𝟙 (C.X 1) + (AlgebraicTopology.DoldKan.Hσ (X := S) 0).f 1 := by
    rw [AlgebraicTopology.DoldKan.P_succ (X := S) 0, AlgebraicTopology.DoldKan.P_zero,
      HomologicalComplex.comp_f, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
      Category.id_comp]
  rw [hp, hh]
  change 𝟙 (C.X 1) + -d = 𝟙 (C.X 1) - d
  exact (sub_eq_add_neg _ _).symm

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
  have hid := Rep.id_apply (A := S.obj (op ⦋1⦌))
    (standardSymbol ℤ G 1 (vertices u) 1)
  rw [hid]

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
  let e1 : B.X 1 ⟶ (standardComplex ℤ G).X 1 :=
    (Rep.barComplex.isoStandardComplex ℤ G).hom.f 1
  let b1 : (standardComplex ℤ G).X 1 ⟶ B.X 1 := (basisIso ℤ G 1).hom
  let x : (B.X 1).V := ((nativeInclusion ℤ G).f 1).hom (z1 u)
  have hstd := congrArg b1.hom (native_to_standard u)
  have hc := congrArg (fun f : B.X 1 ⟶ B.X 1 => f.hom x)
    (nativeBarToStandard_comp_basisIso ℤ G 1)
  have hleft : b1.hom (e1.hom x) = x := by
    change (e1 ≫ b1).hom x = x at hc
    exact (Rep.comp_apply e1 b1 x).symm.trans hc
  have hvalue : b1.hom (standardSymbol ℤ G 1 (vertices u) 1) = raw1 u := by
    have hb := basisIso_hom_single ℤ G 1 (vertices u) 1
    have hvertices : (fun i : Fin 1 =>
        ((vertices u) i.castSucc)⁻¹ * (vertices u) i.succ) = ![g] := by
      funext i
      fin_cases i
      simp [vertices]
    have hu : (vertices u) 0 = u := rfl
    exact hb.trans (congrArg₂ Finsupp.single hvertices
      (congrArg (fun a => MonoidAlgebra.single a 1) hu))
  have hidentity : b1.hom (standardSymbol ℤ G 1 (repeated u) 1) = identity1 u := by
    have hb := basisIso_hom_single ℤ G 1 (repeated u) 1
    have hrepeated : (fun i : Fin 1 =>
        ((repeated u) i.castSucc)⁻¹ * (repeated u) i.succ) = (fun _ => 1) := by
      funext i
      fin_cases i
      simp [repeated]
    have hu : (repeated u) 0 = u := rfl
    exact hb.trans (congrArg₂ Finsupp.single hrepeated
      (congrArg (fun a => MonoidAlgebra.single a 1) hu))
  change b1.hom (e1.hom x) = _ at hstd
  rw [hleft, map_sub] at hstd
  exact hstd.trans (congrArg₂ (· - ·) hvalue hidentity)

private lemma coefficient_raw_one (u v : G) : coefficient (raw1 u) (fun _ => 1) v = 0 := by
  change ((Finsupp.single ![g] (MonoidAlgebra.single u (1 : ℤ)) :
    (Fin 1 → G) →₀ MonoidAlgebra ℤ G) (fun _ => 1)).coeff v = 0
  simp [Finsupp.single_apply, tuple_ne_identity, Ne.symm tuple_ne_identity]

private lemma coefficient_identity (u v : G) : coefficient (identity1 u) (fun _ => 1) v =
    (MonoidAlgebra.single u (1 : ℤ)).coeff v := by
  change ((Finsupp.single (fun _ : Fin 1 => (1 : G)) (MonoidAlgebra.single u (1 : ℤ)) :
    (Fin 1 → G) →₀ MonoidAlgebra ℤ G) (fun _ => 1)).coeff v = _
  rw [Finsupp.single_eq_same]

private lemma coefficient_native_one (u v : G) : coefficient
    (((nativeInclusion ℤ G).f 1).hom (z1 u)) (fun _ => 1) v =
      -(MonoidAlgebra.single u (1 : ℤ)).coeff v := by
  rw [native_one_value, coefficient_sub, coefficient_raw_one, coefficient_identity, zero_sub]

example : ((nativeInclusion ℤ G).f 1).hom (z1 h) = raw1 h - identity1 h := native_one_value h

example : coefficient (((nativeInclusion ℤ G).f 1).hom (z1 h)) (fun _ => 1) h = -1 := by
  rw [coefficient_native_one]
  simp

example : coefficient ((rawInclusion ℤ G 1).hom (z1 h)) (fun _ => 1) h = 0 := by
  change coefficient ((rawSection 1).hom (z1 h)) (fun _ => 1) h = 0
  exact (congrArg (fun x => coefficient x (fun _ => 1) h) (raw_inclusion_one h)).trans
    (coefficient_raw_one h h)

example : (nativeInclusion ℤ G).f 1 ≠ rawInclusion ℤ G 1 := by
  intro hh
  change (nativeInclusion ℤ G).f 1 = rawSection 1 at hh
  have hx := congrArg (fun f : Q.X 1 ⟶ B.X 1 => coefficient (f.hom (z1 h)) (fun _ => 1) h) hh
  have hn : coefficient (((nativeInclusion ℤ G).f 1).hom (z1 h)) (fun _ => 1) h = -1 := by
    rw [coefficient_native_one]
    simp
  have hr : coefficient ((rawSection 1).hom (z1 h)) (fun _ => 1) h = 0 :=
    (congrArg (fun x => coefficient x (fun _ => 1) h) (raw_inclusion_one h)).trans
      (coefficient_raw_one h h)
  exact (by decide : (-1 : ℤ) ≠ 0) (hn.symm.trans (hx.trans hr))

private lemma projection_one (u : G) : ((nativeProjection ℤ G).f 1).hom (raw1 u) = z1 u := by
  rw [nativeProjection_f]
  have hh := rawProjection_single_single ℤ G 1 ![g] u 1
  have hng : IsNondegenerate G (![g] : Fin 1 → G) := by
    intro i
    fin_cases i
    exact g_ne_one
  rw [dite_eq_left hng] at hh
  exact hh

private lemma projection_two : ((nativeProjection ℤ G).f 2).hom raw2 = z2 := by
  rw [nativeProjection_f]
  have hh := rawProjection_single_single ℤ G 2 ![g, g] 1 1
  have hng : IsNondegenerate G (![g, g] : Fin 2 → G) := by
    intro i
    fin_cases i <;> exact g_ne_one
  rw [dite_eq_left hng] at hh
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
  have hhead : (![g, g] : Fin 2 → G) 0 = g := rfl
  rw [hhead] at hd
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
    ((B.d 2 1).hom ((rawSection 2).hom z2)) (fun _ => 1) 1 = -1 := by
  rw [raw_inclusion_two, raw_boundary_two]
  rw [coefficient_add, coefficient_add, coefficient_raw_one, coefficient_raw_one]
  dsimp only [coefficient, readCoefficient]
  simp only [zero_add, add_zero]
  change ((Finsupp.single (fun _ : Fin 1 => (1 : G))
    (MonoidAlgebra.single (1 : G) (-1 : ℤ))) (fun _ : Fin 1 => (1 : G))).coeff 1 = -1
  simp only [Finsupp.single_eq_same, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

private lemma raw_normalized_boundary_identity_coefficient : coefficient
    ((rawSection 1).hom ((Q.d 2 1).hom z2)) (fun _ => 1) 1 = 0 := by
  rw [normalized_boundary_two, map_add, raw_inclusion_one, raw_inclusion_one]
  rw [coefficient_add, coefficient_raw_one, coefficient_raw_one, add_zero]

example : coefficient ((B.d 2 1).hom ((rawInclusion ℤ G 2).hom z2))
    (fun _ => 1) 1 = -1 := raw_boundary_identity_coefficient

example : coefficient ((rawInclusion ℤ G 1).hom ((Q.d 2 1).hom z2))
    (fun _ => 1) 1 = 0 := raw_normalized_boundary_identity_coefficient

private lemma native_normalized_boundary_identity_coefficient : coefficient
    (((nativeInclusion ℤ G).f 1).hom ((Q.d 2 1).hom z2)) (fun _ => 1) 1 = -1 := by
  rw [normalized_boundary_two, map_add, coefficient_add,
    coefficient_native_one, coefficient_native_one]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, g_ne_one, Ne.symm g_ne_one]

example : coefficient (((nativeInclusion ℤ G).f 1).hom ((Q.d 2 1).hom z2))
    (fun _ => 1) 1 = -1 := native_normalized_boundary_identity_coefficient

example : coefficient ((B.d 2 1).hom (((nativeInclusion ℤ G).f 2).hom z2))
    (fun _ => 1) 1 = -1 := by
  have hc := congrArg (fun f : Q.X 2 ⟶ B.X 1 => coefficient (f.hom z2) (fun _ => 1) 1)
    ((nativeInclusion ℤ G).comm 2 1)
  have hleft := Rep.comp_apply ((nativeInclusion ℤ G).f 2) (B.d 2 1) z2
  have hright := Rep.comp_apply (Q.d 2 1) ((nativeInclusion ℤ G).f 1) z2
  exact (congrArg (fun x => coefficient x (fun _ => 1) 1) hleft.symm).trans
    (hc.trans ((congrArg (fun x => coefficient x (fun _ => 1) 1) hright).trans
      native_normalized_boundary_identity_coefficient))

example : (rawInclusion ℤ G 2) ≫ B.d 2 1 ≠ Q.d 2 1 ≫ rawInclusion ℤ G 1 := by
  intro hh
  change rawSection 2 ≫ B.d 2 1 = Q.d 2 1 ≫ rawSection 1 at hh
  have hx := congrArg (fun f : Q.X 2 ⟶ B.X 1 => coefficient (f.hom z2) (fun _ => 1) 1) hh
  have hl := Rep.comp_apply (rawSection 2) (B.d 2 1) z2
  have hr := Rep.comp_apply (Q.d 2 1) (rawSection 1) z2
  have he : coefficient ((B.d 2 1).hom ((rawSection 2).hom z2)) (fun _ => 1) 1 =
      coefficient ((rawSection 1).hom ((Q.d 2 1).hom z2)) (fun _ => 1) 1 :=
    (congrArg (fun x => coefficient x (fun _ => 1) 1) hl.symm).trans
      (hx.trans (congrArg (fun x => coefficient x (fun _ => 1) 1) hr))
  exact (by decide : (-1 : ℤ) ≠ 0)
    (raw_boundary_identity_coefficient.symm.trans
      (he.trans raw_normalized_boundary_identity_coefficient))

example : (nativeInclusion ℤ G).f 2 ≫ B.d 2 1 = Q.d 2 1 ≫ (nativeInclusion ℤ G).f 1 :=
  (nativeInclusion ℤ G).comm 2 1

end Rep.NormalizedBar.NativeSectionTests
