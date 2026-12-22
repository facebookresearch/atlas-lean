/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroupCard
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SeventeenCM
open BinaryQuadraticForm BinaryQuadraticForm.FormClass
private instance negDisc : Fact (¬ IsSquare (-1091 : ℤ)) := ⟨by
  rintro ⟨v, h⟩; nlinarith [sq_nonneg v]⟩
private instance congrDisc : Fact ((-1091 : ℤ)%4 = 0 ∨ (-1091 : ℤ)%4 = 1) := ⟨by decide⟩
private abbrev Cl := FormClass (-1091)
private noncomputable abbrev f (a b c : ℤ) (hd : discrim a b c = -1091) (hp : Int.gcd
    (Int.gcd a b : ℤ) c = 1) : Cl := mk a b c hd hp
private noncomputable abbrev α : Cl := f (3) (1) (91) (by decide) (by decide)
private noncomputable abbrev β : Cl := f (7) (1) (39) (by decide) (by decide)
private noncomputable abbrev g1 : Cl := f (3) (199041925) (3301473992308893) (by decide) (by decide)
private lemma red1 : g1 = f (3) (1) (91) (by decide) (by decide) :=
  by
    apply mk_eq_mk_iff.mpr
    exact (properlyEquivalent_iff_exists.mpr ⟨1, -33173654, 0, 1, by decide, by decide⟩)
private noncomputable abbrev g2 : Cl := f (9) (199041925) (1100491330769631) (by decide) (by decide)
private lemma step2 : g1 * g1 = g2 :=
  mk_mul_mk (a₁ := 3) (a₂ := 3) (b := 199041925) (j := 1100491330769631) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g3 : Cl := f (27) (199041925) (366830443589877) (by decide) (by decide)
private lemma step3 : g2 * g1 = g3 :=
  mk_mul_mk (a₁ := 9) (a₂ := 3) (b := 199041925) (j := 366830443589877) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g4 : Cl := f (81) (199041925) (122276814529959) (by decide) (by decide)
private lemma step4 : g3 * g1 = g4 :=
  mk_mul_mk (a₁ := 27) (a₂ := 3) (b := 199041925) (j := 122276814529959) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g5 : Cl := f (243) (199041925) (40758938176653) (by decide) (by decide)
private lemma step5 : g4 * g1 = g5 :=
  mk_mul_mk (a₁ := 81) (a₂ := 3) (b := 199041925) (j := 40758938176653) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g6 : Cl := f (729) (199041925) (13586312725551) (by decide) (by decide)
private lemma red6 : g6 = f (7) (1) (39) (by decide) (by decide) :=
  by
    apply mk_eq_mk_iff.mpr
    exact (properlyEquivalent_iff_exists.mpr ⟨-136517, -1365171, 1, 10, by decide, by decide⟩)
private lemma step6 : g5 * g1 = g6 :=
  mk_mul_mk (a₁ := 243) (a₂ := 3) (b := 199041925) (j := 13586312725551) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g7 : Cl := f (2187) (199041925) (4528770908517) (by decide) (by decide)
private lemma step7 : g6 * g1 = g7 :=
  mk_mul_mk (a₁ := 729) (a₂ := 3) (b := 199041925) (j := 4528770908517) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g8 : Cl := f (6561) (199041925) (1509590302839) (by decide) (by decide)
private lemma step8 : g7 * g1 = g8 :=
  mk_mul_mk (a₁ := 2187) (a₂ := 3) (b := 199041925) (j := 1509590302839) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g9 : Cl := f (19683) (199041925) (503196767613) (by decide) (by decide)
private lemma step9 : g8 * g1 = g9 :=
  mk_mul_mk (a₁ := 6561) (a₂ := 3) (b := 199041925) (j := 503196767613) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g10 : Cl := f (59049) (199041925) (167732255871) (by decide)
    (by decide)
private lemma step10 : g9 * g1 = g10 :=
  mk_mul_mk (a₁ := 19683) (a₂ := 3) (b := 199041925) (j := 167732255871) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g11 : Cl := f (177147) (199041925) (55910751957) (by decide)
    (by decide)
private lemma step11 : g10 * g1 = g11 :=
  mk_mul_mk (a₁ := 59049) (a₂ := 3) (b := 199041925) (j := 55910751957) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g12 : Cl := f (531441) (199041925) (18636917319) (by decide)
    (by decide)
private lemma step12 : g11 * g1 = g12 :=
  mk_mul_mk (a₁ := 177147) (a₂ := 3) (b := 199041925) (j := 18636917319) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g13 : Cl := f (1594323) (199041925) (6212305773) (by decide)
    (by decide)
private lemma step13 : g12 * g1 = g13 :=
  mk_mul_mk (a₁ := 531441) (a₂ := 3) (b := 199041925) (j := 6212305773) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g14 : Cl := f (4782969) (199041925) (2070768591) (by decide)
    (by decide)
private lemma step14 : g13 * g1 = g14 :=
  mk_mul_mk (a₁ := 1594323) (a₂ := 3) (b := 199041925) (j := 2070768591) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g15 : Cl := f (14348907) (199041925) (690256197) (by decide)
    (by decide)
private lemma step15 : g14 * g1 = g15 :=
  mk_mul_mk (a₁ := 4782969) (a₂ := 3) (b := 199041925) (j := 690256197) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g16 : Cl := f (43046721) (199041925) (230085399) (by decide)
    (by decide)
private lemma step16 : g15 * g1 = g16 :=
  mk_mul_mk (a₁ := 14348907) (a₂ := 3) (b := 199041925) (j := 230085399) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private noncomputable abbrev g17 : Cl := f (129140163) (199041925) (76695133) (by decide)
    (by decide)
private lemma red17 : g17 = f (1) (1) (273) (by decide) (by decide) :=
  by
    apply mk_eq_mk_iff.mpr
    exact (properlyEquivalent_iff_exists.mpr ⟨-84, -8689, 109, 11275, by decide, by decide⟩)
private lemma step17 : g16 * g1 = g17 :=
  mk_mul_mk (a₁ := 43046721) (a₂ := 3) (b := 199041925) (j := 76695133) (D := -1091)
    (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
    (hd := by decide) (hp := by decide) rfl rfl
private lemma classPowers : α ^ 6 = β ∧ α ^ 17 = 1 := by
  have e : α = g1 := red1.symm
  rw [e]; constructor
  · rw [pow_succ _ 5, pow_succ _ 4, pow_succ _ 3, pow_succ _ 2, pow_succ _ 1, pow_one,
      step2, step3, step4, step5, step6, red6]
  · rw [pow_succ _ 16, pow_succ _ 15, pow_succ _ 14, pow_succ _ 13, pow_succ _ 12, pow_succ
      _ 11, pow_succ _ 10, pow_succ _ 9, pow_succ _ 8, pow_succ _ 7, pow_succ _ 6, pow_succ _
      5, pow_succ _ 4, pow_succ _ 3, pow_succ _ 2, pow_succ _ 1, pow_one, step2, step3, step4,
      step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15,
      step16, step17, red17]
    rfl
private lemma isNontrivial : α ≠ 1 := by
  intro h
  have e : ProperlyEquivalent (3, 1, 91) (1, 1, 273) := mk_eq_mk_iff.mp h
  obtain ⟨x, y, z, w, det, eq⟩ := properlyEquivalent_iff_exists.mp e
  have fst : (1 : ℤ) = 3 * x ^ 2 + x * z + 91 * z ^ 2 := by simpa using congrArg Prod.fst eq
  have bound : 1091 * z ^ 2 ≤ 12 := by nlinarith [sq_nonneg (6 * x + z)]
  have zn : z = 0 := by
    have zz : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z := by omega
    rcases zz with h|h|h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z ≤ 0 by omega) (show z + 1 ≤ 0 by omega)]
    · exact h
    · nlinarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z - 1 by omega)]
  rw [zn] at fst; omega
private lemma order : orderOf α = 17 := by
  have prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact orderOf_eq_prime classPowers.2 isNontrivial
private instance prime293 : Fact (Nat.Prime 293) := ⟨by norm_num⟩
private abbrev F := ZMod 293
private def js : Fin 17 → F := ![3, 41, 105, 52, 232, 253, 199, 272, 23, 85, 156, 289, 203,
    159, 172, 35, 79]
private def coeff : List F := [153, 30, 254, 194, 232, 256, 278, 60, 0, 74, 273, 209, 106,
    279, 97, 39, 279, 1]
private def horner (l : List F) (x : F) := l.foldr (fun a b => a + x * b) 0
private def k (j : F) := j / (1728 - j)
private def a (j : F) := 3 * k j
private def b (j : F) := 2 * k j
private def J (a b : F) := 1728 * 4 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)
private def nbr3 (j : F) := ((List.finRange 293).filter (fun x =>
    3 * x ^ 4 + 6 * a j * x ^ 2 + 12 * b j * x - (a j) ^ 2 = 0)).map (fun x => J (a j - 10
        * (3 * x ^ 2 + a j)) (b j - 14 * (5 * x ^ 3 + 3 * a j * x + 2 * b j)))
private def s7 (t : F) := (t ^ 2 + 13 * t + 49) * (t ^ 2 + 245 * t + 2401) ^ 3 / t ^ 7
private def d7 (t : F) := (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t
private def nbr7 (j : F) := ((List.finRange 293).filter fun t => t ≠ 0 ∧ s7 t = j).map (fun
    t => d7 t)
private lemma nbrs : ∀ i : Fin 17, (nbr3 (js i)).Perm [js (i - 1), js (i + 1)] ∧
    (nbr7 (js i)).Perm [js (i - 6), js (i + 6)] := by decide +kernel
private lemma poly : ∀ y : F,
    horner coeff y = ((List.finRange 17).map (fun i => y - js i)).prod := by
  decide +kernel
private def mask : ℕ :=
    9248938232079160737261423097449729211062279038682900649748876150083337078455243253204562
private def chi (w : F) : ℤ := if w = 0 then 0 else if mask.testBit w.val then 1 else -1
private def trace (u v : F) : ℤ := -∑ x : F, chi (x ^ 3 + u * x + v)
private def W (u v : F) : WeierstrassCurve F := ⟨0, 0, 0, u, v⟩
private lemma traceSpec (u v : F) (el : (W u v).IsElliptic) : (W u
    v).toAffine.frobeniusTrace = trace u v := by
  classical
  let E := (W u v).toAffine
  have e : {z : F × F // E.Equation z.1 z.2} ≃ Σ x : F, {y : F // y ^ 2 = x ^ 3 + u * x + v} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, by simpa [E, W,
        WeierstrassCurve.Affine.equation_iff] using h⟩⟩
      invFun := fun ⟨x, y⟩ => ⟨(x, y.val), by simpa [E, W,
          WeierstrassCurve.Affine.equation_iff] using y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card (z : F) : (Nat.card {y : F // y ^ 2 = z} : ℤ) = chi z + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide +kernel : ∀ z : F, ((Finset.univ.filter fun y : F => y ^ 2 = z).card :
        ℤ) = chi z + 1) z
  rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
      WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_zmod, Nat.card_congr e, Nat.card_sigma]; push_cast
  simp only [card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  unfold trace; ring
private lemma twist (d u v : F) (hd : d ≠ 0) : trace (d ^ 2 * u) (d ^ 3 * v) = chi d *
    trace u v := by
  let e := Equiv.mulLeft₀ d hd
  have mulChi : ∀ x y : F, chi (x * y) = chi x * chi y := by decide +kernel
  have powChi : ∀ x : F, chi (x ^ 3) = chi x := by decide +kernel
  unfold trace; rw [←Equiv.sum_comp e (fun x => chi (x ^ 3 + d ^ 2 * u * x + d ^ 3 * v))]
  change -(∑ x : F, chi ((d * x) ^ 3 + d ^ 2 * u * (d * x) + d ^ 3 * v)) = _
  simp_rw [show ∀ x : F, (d * x) ^ 3 + d ^ 2 * u * (d * x) + d ^ 3 * v = d ^ 3 * (x ^ 3 + u
      * x + v) by intro x; ring, mulChi, powChi]
  rw [←Finset.mul_sum]; ring
private lemma modelJ (u v : F) (h : (W u v).IsElliptic) : (W u v).j = J u v := by
  have de : (W u v).Δ = -16 * (4 * u ^ 3 + 27 * v ^ 2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have c : (W u v).c₄ = -48 * u := by
    simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  rw [WeierstrassCurve.j_eq, de, c]; unfold J
  rw [mul_inv_rev, div_eq_mul_inv]; have ce : ((-16 : F)⁻¹) * (-48) ^ 3 = 1728 * 4 := by
    decide +kernel
  linear_combination (4 * u ^ 3 + 27 * v ^ 2)⁻¹ * u ^ 3 * ce
private lemma normData (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (hd : 4 * u ^ 3 + 27 * v ^ 2 ≠ 0) :
    let j := J u v
    let d := (3 * v) / (2 * u)
    j ≠ 0 ∧ j ≠ 1728 ∧ d ≠ 0 ∧ d ^ 2 * a j = u ∧ d ^ 3 * b j = v := by
  have h1728 : (1728 : F) ≠ 0 := by decide
  have h4 : (4 : F) ≠ 0 := by decide
  have h27 : (27 : F) ≠ 0 := by decide
  have eq : 1728 - J u v = 1728 * 27 * v ^ 2 / (4 * u ^ 3 + 27 * v ^ 2) := by
    unfold J; field_simp [hd]; ring
  have en : 1728 - J u v ≠ 0 := eq ▸ div_ne_zero (mul_ne_zero (mul_ne_zero h1728 h27)
      (pow_ne_zero _ hv)) hd
  have kr : k (J u v) = 4 * u ^ 3 / (27 * v ^ 2) := by
    unfold k; rw [eq]; unfold J; rw [div_div_div_cancel_right₀ hd]
    field_simp [hv]
  dsimp only
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero h1728 h4) (pow_ne_zero _ hu)) hd,
    fun e => en (by rw [e, sub_self]), div_ne_zero (mul_ne_zero (by decide) hv)
        (mul_ne_zero (by decide) hu), ?_, ?_⟩
  all_goals (simp only [a, b, kr]; field_simp [hu, hv]; ring_nf; decide +kernel)
private def hits (j : F) := trace (a j) (b j) = 9 ∨ trace (a j) (b j) = -9
private instance dHits (j : F) : Decidable (hits j) := by unfold hits; infer_instance
set_option maxHeartbeats 2000000 in
-- The census evaluates the trace at each of the 293 invariants.
private lemma scan (n : Fin 293) : hits (n.val : F) ↔ ∃ i, js i = (n.val : F) := by
  by_cases h0 : n.val < 20
  · let k : Fin 20 := ⟨n.val - 0, by omega⟩
    have eq : k.val + 0 = n.val := by simp [k]
    have cert : ∀ k : Fin 20, hits ((k.val + 0 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 0 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h20 : n.val < 40
  · let k : Fin 20 := ⟨n.val - 20, by omega⟩
    have eq : k.val + 20 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 20 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 20 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h40 : n.val < 60
  · let k : Fin 20 := ⟨n.val - 40, by omega⟩
    have eq : k.val + 40 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 40 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 40 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h60 : n.val < 80
  · let k : Fin 20 := ⟨n.val - 60, by omega⟩
    have eq : k.val + 60 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 60 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 60 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h80 : n.val < 100
  · let k : Fin 20 := ⟨n.val - 80, by omega⟩
    have eq : k.val + 80 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 80 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 80 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h100 : n.val < 120
  · let k : Fin 20 := ⟨n.val - 100, by omega⟩
    have eq : k.val + 100 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 100 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 100 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h120 : n.val < 140
  · let k : Fin 20 := ⟨n.val - 120, by omega⟩
    have eq : k.val + 120 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 120 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 120 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h140 : n.val < 160
  · let k : Fin 20 := ⟨n.val - 140, by omega⟩
    have eq : k.val + 140 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 140 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 140 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h160 : n.val < 180
  · let k : Fin 20 := ⟨n.val - 160, by omega⟩
    have eq : k.val + 160 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 160 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 160 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h180 : n.val < 200
  · let k : Fin 20 := ⟨n.val - 180, by omega⟩
    have eq : k.val + 180 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 180 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 180 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h200 : n.val < 220
  · let k : Fin 20 := ⟨n.val - 200, by omega⟩
    have eq : k.val + 200 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 200 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 200 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h220 : n.val < 240
  · let k : Fin 20 := ⟨n.val - 220, by omega⟩
    have eq : k.val + 220 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 220 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 220 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h240 : n.val < 260
  · let k : Fin 20 := ⟨n.val - 240, by omega⟩
    have eq : k.val + 240 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 240 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 240 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h260 : n.val < 280
  · let k : Fin 20 := ⟨n.val - 260, by omega⟩
    have eq : k.val + 260 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 20, hits ((k.val + 260 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 260 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  by_cases h280 : n.val < 293
  · let k : Fin 13 := ⟨n.val - 280, by omega⟩
    have eq : k.val + 280 = n.val := by dsimp [k]; omega
    have cert : ∀ k : Fin 13, hits ((k.val + 280 : ℕ) : F) ↔
        ∃ i, js i = ((k.val + 280 : ℕ) : F) := by
      decide +kernel
    simpa only [eq] using cert k
  omega
private lemma hitIff (j : F) : hits j ↔ ∃ i, js i = j := by
  simpa only [ZMod.natCast_zmod_val] using scan ⟨j.val, ZMod.val_lt j⟩
set_option maxHeartbeats 1500000 in
-- The two exceptional fibers use separate traces for all twists.
private lemma zeroCases : (∀ v : F, trace 0 v ≠ 9) ∧ (∀ u : F, trace u 0 ≠ 9) := by decide +kernel
private lemma locus (j : F) : (∃ u v : F, ∃ _el : (W u v).IsElliptic,
    (W u v).j = j ∧ (W u v).toAffine.frobeniusTrace = 9) ↔ ∃ i, js i = j := by
  constructor
  · rintro ⟨u, v, el, he, ht⟩; rw [modelJ u v el] at he; subst j
    rw [traceSpec u v el] at ht
    have hu : u ≠ 0 := fun e => zeroCases.1 _ (e ▸ ht)
    have hv : v ≠ 0 := fun e => zeroCases.2 _ (e ▸ ht)
    have hd : 4 * u ^ 3 + 27 * v ^ 2 ≠ 0 := by
      have n := el.isUnit.ne_zero; intro e; apply n
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -16 * e
    obtain ⟨_, _, d, ua, vb⟩ := normData u v hu hv hd
    have h := twist (3 * v / (2 * u)) (a (J u v)) (b (J u v)) d
    rw [ua, vb, ht] at h
    have signs : ∀ x : F, x ≠ 0 → chi x = 1 ∨ chi x = -1 := by decide +kernel
    apply (hitIff _).mp; unfold hits
    rcases signs _ d with pos|neg
    · rw [pos, one_mul] at h; exact Or.inl h.symm
    · rw [neg, neg_one_mul] at h; exact Or.inr (by omega)
  · rintro ⟨i, rfl⟩
    have ok : ∀ i : Fin 17, ∃ d ∈ ([1, 2] : List F),
        let u := d ^ 2 * a (js i)
        let v := d ^ 3 * b (js i)
        (W u v).Δ ≠ 0 ∧ J u v = js i ∧ trace u v = 9 := by decide +kernel
    obtain ⟨d, _, dd, jj, tt⟩ := ok i
    let el : (W (d ^ 2 * a (js i)) (d ^ 3 * b (js i))).IsElliptic := ⟨isUnit_iff_ne_zero.mpr dd⟩
    exact ⟨_, _, el, (modelJ _ _ el).trans jj, (traceSpec _ _ el).trans tt⟩

private def formList : List (ℤ × ℤ × ℤ) := [
  (1, 1, 273),
  (3, 1, 91),
  (9, -5, 31),
  (15, -7, 19),
  (5, 3, 55),
  (15, 13, 21),
  (7, 1, 39),
  (13, -1, 21),
  (11, -3, 25),
  (11, 3, 25),
  (13, 1, 21),
  (7, -1, 39),
  (15, -13, 21),
  (5, -3, 55),
  (15, 7, 19),
  (9, 5, 31),
  (3, -1, 91)]
private def goodForm (q : ℤ × ℤ × ℤ) :=
  0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -1091 ∧ Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1
private instance goodFormDec (q : ℤ × ℤ × ℤ) : Decidable (goodForm q) := by
  unfold goodForm; infer_instance
private lemma formCard : gaussClassNumber (-1091) = 17 := by
  have eq : primitiveReducedForms (-1091) = formList.toFinset := by
    ext ⟨a,b,c⟩
    rw [mem_primitiveReducedForms,List.mem_toFinset]
    have spec : BinaryQuadraticForm.IsGaussReduced a b c ∧ discrim a b c = -1091 ∧
        Int.gcd (Int.gcd a b : ℤ) c = 1 ↔ goodForm (a,b,c) := by
      simp only [BinaryQuadraticForm.IsGaussReduced,goodForm,discrim]
      omega
    rw [spec]; constructor
    · rintro ⟨ha,hb,hc,he,hd,hg⟩
      have b2 : b^2 ≤ a^2 := by nlinarith [sq_abs b,abs_nonneg b]
      have ab : a ≤ 33 := by
        nlinarith [mul_nonneg (show 0≤a by omega) (sub_nonneg.mpr hc),sq_nonneg (a-33)]
      have bl : -a ≤ b ∧ b ≤ a := abs_le.mp hb
      let i : Fin 34 := ⟨a.toNat,by omega⟩
      let j : Fin 67 := ⟨(b+33).toNat,by omega⟩
      have ia : (i.val:ℤ)=a := by dsimp [i]; omega
      have jb : (j.val:ℤ)-33=b := by dsimp [j]; omega
      have cc : (b^2+1091)/(4*a)=c := by
        rw [show b^2+1091=4*a*c by linarith,Int.mul_ediv_cancel_left _ (by positivity)]
      have cert : ∀ i : Fin 34, ∀ j : Fin 67,
          let u : ℤ := i.val
          let v : ℤ := (j.val : ℤ)-33
          goodForm (u,v,(v^2+1091)/(4*u)) → (u,v,(v^2+1091)/(4*u)) ∈ formList :=
        by decide +kernel
      have h := cert i j; dsimp only at h; rw [ia,jb,cc] at h
      exact h ⟨ha,hb,hc,he,hd,hg⟩
    · exact (by decide +kernel : ∀ q∈formList, goodForm q) _
  rw [← card_primitiveReducedForms,eq]; decide +kernel
end SeventeenCM
open SeventeenCM BinaryQuadraticForm BinaryQuadraticForm.FormClass WeierstrassCurve

/-- **Degree-three and degree-seven cycles on the CM trace locus over 293.**
The norm equation is $4\cdot293=9^2+1091$. For discriminant $-1091$ the positive form
class group has order 17. The class of $(3,1,91)$ has order 17, and its sixth power is
$(7,1,39)$. The invariants of short equations of trace nine, in one of the two orientations
of the degree-three cycle, are
$3,41,105,52,232,253,199,272,23,85,156,289,203,159,172,35,79$.
The degree-seven neighbors are six positions ahead and behind. The product of the linear
factors at those invariants has coefficients in increasing order
$153,30,254,194,232,256,278,60,0,74,273,209,106,279,97,39,279,1$ modulo 293.
If one identifies the roots of the Hilbert class polynomial with this locus by CM reduction,
this product gives its reduction. The finite computation uses no such identification.

Source: derived from a question posed as an exercise in Andrew Sutherland,
MIT 18.783 Elliptic Curves,
Spring 2021, Problem Set 11, Problem 1(a,b), p. 2,
<https://math.mit.edu/classes/18.783/2021/ProblemSet11.pdf#page=2>. The prime, orientation,
cycle and coefficients are fixed here. -/
public theorem degrees_three_and_seven_on_the_seventeen_cm_roots_over_293 :
    letI p293 : Fact (Nat.Prime 293) := ⟨by norm_num⟩
    letI discNeg : Fact (¬ IsSquare (-1091 : ℤ)) := ⟨by rintro ⟨v, h⟩; nlinarith [sq_nonneg v]⟩
    letI discMod : Fact ((-1091 : ℤ)%4 = 0 ∨ (-1091 : ℤ)%4 = 1) := ⟨by decide⟩
    let g := mk (D := -1091) 3 1 91 (by decide) (by decide)
    let h := mk (D := -1091) 7 1 39 (by decide) (by decide)
    let cycle : Fin 17 → ZMod 293 :=
      ![3, 41, 105, 52, 232, 253, 199, 272, 23, 85, 156, 289, 203, 159, 172, 35, 79]
    let coeffs : List (ZMod 293) := [153, 30, 254, 194, 232, 256, 278, 60, 0, 74, 273, 209,
        106, 279, 97, 39, 279, 1]
    Nat.card (posDefSubgroup (-1091) (by decide)) = 17 ∧ orderOf g = 17 ∧ g ^ 6 = h ∧
      Function.Injective cycle ∧
      (∀ j, (∃ u v : ZMod 293, let W : WeierstrassCurve (ZMod 293) := ⟨0, 0, 0, u, v⟩
        ∃ _el : W.IsElliptic, W.j = j ∧ W.toAffine.frobeniusTrace = 9) ↔ ∃ i, cycle i = j) ∧
      (∀ y, coeffs.foldr (fun a b => a + y * b) 0 = ((List.finRange 17).map (fun i => y -
          cycle i)).prod) ∧
      ∀ i, let j := cycle i
        let k := j / (1728 - j)
        let a := 3 * k
        let b := 2 * k
        let J (A B : ZMod 293) := 1728 * 4 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2)
        let u := ((List.finRange 293).filter (fun x => 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b *
            x - a ^ 2 = 0)).map
          (fun x => J (a - 10 * (3 * x ^ 2 + a)) (b - 14 * (5 * x ^ 3 + 3 * a * x + 2 * b)))
        let v := ((List.finRange 293).filter (fun t => t ≠ 0 ∧
          (t ^ 2 + 13 * t + 49) * (t ^ 2 + 245 * t + 2401) ^ 3 / t ^ 7 = j)).map
          (fun t => (t ^ 2 + 13 * t + 49) * (t ^ 2 + 5 * t + 1) ^ 3 / t)
        u.Perm [cycle (i - 1), cycle (i + 1)] ∧ v.Perm [cycle (i - 6), cycle (i + 6)] := by
  refine ⟨(card_posDefSubgroup _).trans formCard, order, classPowers.1, ?_, locus, poly, nbrs⟩
  exact (by decide +kernel : ∀ i j, js i = js j → i = j)
end MetaMathlibExt
