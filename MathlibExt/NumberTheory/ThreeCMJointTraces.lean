/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve
private def models : Fin 3 → ℤ × ℤ := ![(-595, 5586), (-608, 5776), (-9504, 365904)]
private def short {R : Type*} [CommRing R] (a b : ℤ) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
private instance shortNF {R : Type*} [CommRing R] (a b : ℤ) : (short (R := R) a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩
private def poly (a b : ℤ) (x : ℕ) : ℤ := (x : ℤ) ^ 3 + a * x + b
private def signAt (p : ℕ) (a : ℤ) : ℤ :=
  let t := (a % (p : ℤ)).toNat
  if t = 0 then 0 else if t ^ (p / 2)%p = 1 then 1 else -1
private lemma signCorrect {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) : signAt p a =
    legendreSym p a := by
  let x := (a : ZMod p)
  have val : x.val = (a%(p : ℤ)).toNat := by
    simpa only [Int.toNat_natCast] using congrArg Int.toNat (ZMod.val_intCast (n := p) a)
  by_cases h : x = 0
  · rw [signAt, ←val, h, ZMod.val_zero]; simpa using ((legendreSym.eq_zero_iff p a).mpr h).symm
  · have nz : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr h
    rw [signAt, ←val, ite_eq_right nz]
    have e : x.val ^ (p / 2)%p = 1 ↔ x ^ (p / 2) = 1 := by
      have h1 : (1 : ZMod p).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [←h1, ← (ZMod.val_injective p).eq_iff]
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    have spec : x.val ^ (p / 2)%p = 1 ↔ legendreSym p a = 1 := e.trans
        ((ZMod.euler_criterion p h).symm.trans (legendreSym.eq_one_iff p h).symm)
    split_ifs with h1
    · exact (spec.mp h1).symm
    · exact ((legendreSym.eq_one_or_neg_one p h).resolve_left (spec.not.mp h1)).symm
private def net (p : ℕ) (m : ℤ × ℤ) : ℤ :=
  -(∑ x ∈ Finset.range p, signAt p (poly m.1 m.2 x))
private lemma subHEq {A B : Type*} {f : A → B → Prop} {i j : A} (eq : i = j)
    (x : Subtype (f i)) (y : Subtype (f j)) (h : x.val = y.val) : HEq x y := by
  subst j; exact heq_of_eq (Subtype.ext h)
private lemma netEq {p : ℕ} [Fact p.Prime] (hp : 2 < p) (m : ℤ × ℤ)
    (hn : (short (R := ZMod p) m.1 m.2).IsElliptic) :
    (short (R := ZMod p) m.1 m.2).toAffine.frobeniusTrace = net p m := by
  classical
  let W := short (R := ZMod p) m.1 m.2
  have eq : {z : ZMod p × ZMod p // W.toAffine.Equation z.1 z.2} ≃
      Σ x : Fin p, {y : ZMod p // y ^ 2 = ((poly m.1 m.2 x.val : ℤ) : ZMod p)} := by
    let e := ZMod.finEquiv p
    have rhs (x : Fin p) (y : ZMod p) : W.toAffine.Equation (e x) y ↔
        y ^ 2 = ((poly m.1 m.2 x.val : ℤ) : ZMod p) := by
      have ex : e x = (x.val : ZMod p) := by
        cases p with
        | zero => omega
        | succ p => apply Fin.ext; exact (Nat.mod_eq_of_lt x.isLt).symm
      simp [W, short, Affine.equation_iff, poly, ex, pow_two]
    exact { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨e.symm x, ⟨y, (rhs _ _).mp (by simpa)⟩⟩
            invFun := fun ⟨x, y⟩ => ⟨(e x, y.val), (rhs x _).mpr y.property⟩
            left_inv := by rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext; simp [e]
            right_inv := by
              rintro ⟨x, y⟩
              apply Sigma.ext (e.symm_apply_apply _)
              exact subHEq (f := fun x : Fin p => fun y : ZMod p => y ^ 2 = ((poly m.1 m.2
                  x.val : ℤ) : ZMod p)) (e.symm_apply_apply x) _ _ rfl }
  have f (i : Fin p) : (Fintype.card {y : ZMod p // y ^ 2 = ((poly m.1 m.2 i.val : ℤ) :
      ZMod p)} : ℤ) =
      signAt p (poly m.1 m.2 i.val) + 1 := by
    rw [signCorrect hp]; convert legendreSym.card_sqrts p (by omega) (poly m.1 m.2 i.val) using 1
    simp [Fintype.card_subtype]
  change W.toAffine.frobeniusTrace = _
  rw [Affine.frobeniusTrace_eq, Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_zmod, Nat.card_congr eq, Nat.card_sigma]; push_cast
  simp only [Nat.card_eq_fintype_card, f, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => signAt p (poly m.1 m.2 i)) p]; unfold net
  ring
private def good (p : ℕ) := p.Prime ∧ p∉([2, 3, 7, 11, 19] : List ℕ)
private instance goodDec (p : ℕ) : Decidable (good p) := by unfold good; infer_instance
private def pattern (v : Fin 3 → ℤ) : ℕ :=
  (if v 0 = 0 then 4 else 0) + (if v 1 = 0 then 2 else 0) + (if v 2 = 0 then 1 else 0)
private def counts : List ℕ := [16, 21, 22, 22, 25, 20, 21, 20]
private def primes : List ℕ := [23, 43, 37, 29, 5, 17, 31, 13]
private def triples : List (ℤ × ℤ × ℤ) := [(-8, -4, -9), (12, -1, 0), (-6, 0, 7), (2, 0, 0),
  (0, -1, -3), (0, -7, 0), (0, 0, -5), (0, 0, 0)]
private def part0 : List (ℕ × ℤ × ℤ × ℤ) := [
  (5, 0, -1, -3),
  (13, 0, 0, 0),
  (17, 0, -7, 0),
  (23, -8, -4, -9),
  (29, 2, 0, 0),
  (31, 0, 0, -5),
  (37, -6, 0, 7),
  (41, 0, 0, 0)]
private lemma check0 : ∀ r ∈ part0, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part8 : List (ℕ × ℤ × ℤ × ℤ) := [
  (43, 12, -1, 0),
  (47, 0, 13, -12),
  (53, -10, 0, 6),
  (59, 0, 0, -15),
  (61, 0, 15, 0),
  (67, -4, 0, 13),
  (71, -16, 0, -3),
  (73, 0, -11, 0)]
private lemma check8 : ∀ r ∈ part8, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part16 : List (ℕ × ℤ × ℤ × ℤ) := [
  (79, -8, 0, 0),
  (83, 0, -16, 0),
  (89, 0, 0, -9),
  (97, 0, 0, 17),
  (101, 0, 10, 0),
  (103, 0, 0, -4),
  (107, 20, 0, 0),
  (109, 18, 0, 0)]
private lemma check16 : ∀ r ∈ part16, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part24 : List (ℕ × ℤ × ℤ × ℤ) := [
  (113, 2, 0, 21),
  (127, -16, 0, 0),
  (131, 0, -7, 0),
  (137, -10, -23, -3),
  (139, 0, -9, 0),
  (149, 22, -11, 0),
  (151, 24, 0, 0),
  (157, 0, 18, -23)]
private lemma check24 : ∀ r ∈ part24, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part32 : List (ℕ × ℤ × ℤ × ℤ) := [
  (163, 20, -24, -16),
  (167, 0, 0, 0),
  (173, 0, 0, 0),
  (179, -4, 0, 21),
  (181, 0, 0, -25),
  (191, -8, -17, -15),
  (193, 18, 0, 0),
  (197, -26, 22, 0)]
private lemma check32 : ∀ r ∈ part32, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part40 : List (ℕ × ℤ × ℤ × ℤ) := [
  (199, 0, -25, -20),
  (211, 12, 0, 0),
  (223, 0, 0, -1),
  (227, 0, 0, 0),
  (229, 0, 21, -5),
  (233, 22, -1, 0),
  (239, -16, -5, 0),
  (241, 0, 0, 0)]
private lemma check40 : ∀ r ∈ part40, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part48 : List (ℕ × ℤ × ℤ × ℤ) := [
  (251, 0, -23, -27),
  (257, 0, 0, 18),
  (263, -32, -11, 0),
  (269, 0, 0, 30),
  (271, 0, -20, 0),
  (277, -10, 33, 0),
  (281, -26, 0, 0),
  (283, 0, 31, 0)]
private lemma check48 : ∀ r ∈ part48, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part56 : List (ℕ × ℤ × ℤ × ℤ) := [
  (293, 0, 0, 0),
  (307, 0, 0, 0),
  (311, 0, -35, -12),
  (313, 0, -6, 19),
  (317, -34, 0, -27),
  (331, -36, 0, 35),
  (337, 30, 0, 0),
  (347, -4, 37, 0)]
private lemma check56 : ∀ r ∈ part56, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part64 : List (ℕ × ℤ × ℤ × ℤ) := [
  (349, 0, -35, 0),
  (353, 0, 14, -9),
  (359, -8, 31, 0),
  (367, 0, -28, -37),
  (373, 22, 0, 0),
  (379, 12, 0, -25),
  (383, 0, 0, 39),
  (389, -38, -25, -15)]
private lemma check64 : ∀ r ∈ part64, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part72 : List (ℕ × ℤ × ℤ × ℤ) := [
  (397, 0, -7, 2),
  (401, -34, 0, 30),
  (409, 0, 0, 0),
  (419, 0, 40, 24),
  (421, -26, 0, 10),
  (431, -32, 0, 0),
  (433, 0, 0, 29),
  (439, 0, 0, 0)]
private lemma check72 : ∀ r ∈ part72, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part80 : List (ℕ × ℤ × ℤ × ℤ) := [
  (443, 20, 29, 21),
  (449, 2, 0, 39),
  (457, -6, -17, 0),
  (461, 0, 37, 0),
  (463, 40, 41, -31),
  (467, 0, -43, -3),
  (479, 0, -4, 0),
  (487, 24, 0, 43)]
private lemma check80 : ∀ r ∈ part80, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part88 : List (ℕ × ℤ × ℤ × ℤ) := [
  (491, -44, 8, 0),
  (499, -36, -39, 40),
  (503, 0, -44, 0),
  (509, 0, 0, -45),
  (521, 0, 0, -15),
  (523, 0, 0, 0),
  (541, -34, -25, 0),
  (547, -44, 0, 0)]
private lemma check88 : ∀ r ∈ part88, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part96 : List (ℕ × ℤ × ℤ × ℤ) := [
  (557, 46, -47, 0),
  (563, 0, 0, 0),
  (569, 22, 0, 0),
  (571, -4, 40, 0),
  (577, 0, 3, -47),
  (587, 0, -7, -48),
  (593, 0, 34, 0),
  (599, -32, 0, -36)]
private lemma check96 : ∀ r ∈ part96, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part104 : List (ℕ × ℤ × ℤ × ℤ) := [
  (601, 0, 0, 0),
  (607, 0, 0, 0),
  (613, -38, -39, 0),
  (617, -26, 13, -42),
  (619, 0, -24, -1),
  (631, -16, 15, 7),
  (641, 46, 0, -45),
  (643, 0, -49, 41)]
private lemma check104 : ∀ r ∈ part104, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part112 : List (ℕ × ℤ × ℤ × ℤ) := [
  (647, 0, -17, -27),
  (653, 50, 41, 51),
  (659, -44, 0, 0),
  (661, 0, 0, 13),
  (673, 30, 0, 0),
  (677, 0, 0, 0),
  (683, 52, 0, 24),
  (691, 0, -35, 17)]
private lemma check112 : ∀ r ∈ part112, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part120 : List (ℕ × ℤ × ℤ × ℤ) := [
  (701, 2, 50, 0),
  (709, -6, 10, 19),
  (719, 0, -49, 51),
  (727, 0, 37, -53),
  (733, 0, 14, 0),
  (739, 52, -45, 0),
  (743, 40, 0, 0),
  (751, 48, 0, -23)]
private lemma check120 : ∀ r ∈ part120, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part128 : List (ℕ × ℤ × ℤ × ℤ) := [
  (757, -54, 27, -38),
  (761, 0, -55, 0),
  (769, 0, 51, 0),
  (773, 0, 0, 54),
  (787, 0, 0, 0),
  (797, 0, 0, -3),
  (809, -38, -5, 0),
  (811, 0, 0, 0)]
private lemma check128 : ∀ r ∈ part128, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part136 : List (ℕ × ℤ × ℤ × ℤ) := [
  (821, 22, 53, 0),
  (823, -32, -9, -49),
  (827, -44, 0, 0),
  (829, 0, 0, 29),
  (839, 0, 0, -45),
  (853, 0, -26, 0),
  (857, 0, 0, 0),
  (859, 0, 15, -31)]
private lemma check136 : ∀ r ∈ part136, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part144 : List (ℕ × ℤ × ℤ × ℤ) := [
  (863, -8, 0, -36),
  (877, 50, 0, 0),
  (881, 0, -35, 57),
  (883, 12, 51, -56),
  (887, 0, 0, 0),
  (907, -60, 0, 8),
  (911, -16, 0, -60),
  (919, 48, 60, 0)]
private lemma check144 : ∀ r ∈ part144, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part152 : List (ℕ × ℤ × ℤ × ℤ) := [
  (929, 0, 50, 30),
  (937, 0, -47, 0),
  (941, 0, 0, 0),
  (947, 20, 8, 57),
  (953, 58, 0, 0),
  (967, 40, 12, 0),
  (971, 0, 0, -45),
  (977, 46, 0, -27)]
private lemma check152 : ∀ r ∈ part152, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def part160 : List (ℕ × ℤ × ℤ × ℤ) := [
  (983, 0, 0, 51),
  (991, 24, 0, -20),
  (997, 0, -63, 0),
  (1009, 2, 0, 0),
  (1013, 0, 29, -9),
  (1019, 52, 0, 0),
  (1021, 0, 0, 50)]
private lemma check160 : ∀ r ∈ part160, net r.1 (models 0) = r.2.1 ∧
    net r.1 (models 1) = r.2.2.1 ∧ net r.1 (models 2) = r.2.2.2 := by
  decide +kernel
private def rows := part0 ++ part8 ++ part16 ++ part24 ++ part32 ++ part40 ++ part48
    ++ part56 ++ part64 ++ part72 ++ part80 ++ part88 ++ part96 ++ part104
    ++ part112 ++ part120 ++ part128 ++ part136 ++ part144 ++ part152 ++ part160
private lemma valid : ∀ r ∈ rows, net r.1 (models 0) = r.2.1 ∧ net r.1 (models 1) = r.2.2.1
    ∧ net r.1 (models 2) = r.2.2.2 := by
  intro r hr
  have push (l q : List (ℕ × ℤ × ℤ × ℤ)) (a : ∀ x ∈ l, net x.1 (models 0) = x.2.1 ∧ net x.1
      (models 1) = x.2.2.1 ∧ net x.1 (models 2) = x.2.2.2) (b : ∀ x ∈ q, net x.1 (models 0) =
      x.2.1 ∧ net x.1 (models 1) = x.2.2.1 ∧ net x.1 (models 2) = x.2.2.2) : ∀ x ∈ l ++ q, net
      x.1 (models 0) = x.2.1 ∧ net x.1 (models 1) = x.2.2.1 ∧ net x.1 (models 2) = x.2.2.2 :=
      fun x hx => (List.mem_append.mp hx).elim (a x) (b x)
  exact (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _
      (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _ (push _ _
      (push _ _ (push _ _ (push _ _ (check0) check8) check16) check24) check32) check40)
      check48) check56) check64) check72) check80) check88) check96) check104) check112)
      check120) check128) check136) check144) check152) check160) r hr

private def testrow (r : ℕ × ℤ × ℤ × ℤ) : ℕ := pattern ![r.2.1, r.2.2.1, r.2.2.2]
private lemma eligibility : rows.map Prod.fst = (List.range 1025).filter (fun p => decide (good p))
    := by
  decide +kernel
private lemma disc (i : Fin 3) :
    -16 * (4 * (models i).1 ^ 3 + 27 * (models i).2 ^ 2) = ![1404928, -28094464,
        -2897297289216] i := by
  exact (by decide : ∀ i : Fin 3, -16 * (4 * (models i).1 ^ 3 + 27 * (models i).2 ^ 2) =
    ![1404928, -28094464, -2897297289216] i) i
private def bad (p : ℕ) := p ∈ ([2, 3, 7, 11, 19] : List ℕ)
private lemma allGood (p : ℕ) [Fact p.Prime] : (∀ i : Fin 3,
    (short (R := ZMod p) (models i).1 (models i).2).IsElliptic) ↔ ¬bad p := by
  have one (i : Fin 3) : (short (R := ZMod p) (models i).1 (models i).2).IsElliptic ↔
      ¬ (p : ℤ) ∣ -16 * (4 * (models i).1 ^ 3 + 27 * (models i).2 ^ 2) := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, ←ZMod.intCast_zmod_eq_zero_iff_dvd,
      Δ_of_isShortNF]; push_cast; rfl
  simp_rw [one, disc]; have hp := Fact.out (p := Nat.Prime p)
  have divs (n : ℤ) : (p : ℤ) ∣ n ↔ p ∣ n.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := n)).symm
  simp_rw [divs]; have two (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have eq : (∀ i : Fin 3, ¬p ∣ (![1404928, -28094464, -2897297289216] i : ℤ).natAbs) ↔
      ¬p ∣ 1404928 ∧ ¬p ∣ 28094464 ∧ ¬p ∣ 2897297289216 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => ?_⟩
    rcases two i with h|h|h <;> subst i <;> assumption
  rw [eq]; have d (q n : ℕ) (hq : q.Prime) (hn : 0 < n) : p ∣ q ^ n ↔ p = q :=
    ⟨fun h => (Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one,
      fun h => h ▸ dvd_pow_self _ hn.ne'⟩
  rw [show 1404928 = 2 ^ 12 * 7 ^ 3 by decide, show 28094464 = 2 ^ 12 * 19 ^ 3 by decide,
    show 2897297289216 = 2 ^ 12 * 3 ^ 12 * 11 ^ 3 by decide]
  simp only [hp.dvd_mul, d 2 12 (by decide) (by decide), d 3 12 (by decide) (by decide),
    d 7 3 (by decide) (by decide), d 11 3 (by decide) (by decide), d 19 3 (by decide) (by decide),
    bad, List.mem_cons, List.mem_nil_iff, or_false]; tauto

private def picks := (List.range 1025).filter (fun p => decide (good p))
private def lookup (p : ℕ) (i : Fin 3) : ℤ := (rows.find? fun r => r.1 = p).elim 0 fun r =>
    ![r.2.1, r.2.2.1, r.2.2.2] i
private def bins := (List.range 8).map fun k => picks.filter fun p => decide (pattern
    (lookup p) = k)
set_option maxHeartbeats 4000000 in
-- Checking eight bins entails scanning all 167 certified rows.
private lemma computed : picks.length = 167 ∧ bins.map List.length = counts ∧
    bins.map (fun b => b.head?.getD 0) = primes ∧
    bins.map (fun b => let p := b.head?.getD 0; (lookup p 0, lookup p 1, lookup p 2)) = triples
    := by
      decide +kernel
private lemma lookupEq (p : ℕ) [Fact p.Prime] (hp : p ∈ picks) (i : Fin 3) : lookup p i =
    (short (R := ZMod p) (models i).1 (models i).2).toAffine.frobeniusTrace := by
  have mem : p ∈ rows.map Prod.fst := by rw [eligibility]; exact hp
  obtain ⟨r, hr, rp⟩ := List.mem_map.mp mem
  have hs : (rows.find? fun r => decide (r.1 = p)).isSome := List.find?_isSome.mpr ⟨r, hr,
      by simp [rp]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have xp : x.1 = p := by simpa using List.find?_some hx
  have g := valid x (List.mem_of_find?_eq_some hx)
  have gp : good p := of_decide_eq_true (List.mem_filter.mp hp).2
  have big : 2 < p := by
    have h := (Fact.out (p := Nat.Prime p)).two_le
    have nn : p ≠ 2 := fun he => gp.2 (he ▸ List.mem_cons_self ..)
    omega
  rw [netEq big _ ((allGood p).mpr gp.2 i)]
  unfold lookup; rw [hx]; simp only [Option.elim_some]; rw [←xp]
  fin_cases i
  · exact g.1.symm
  · exact g.2.1.symm
  · exact g.2.2.symm
private lemma jvalues (i : Fin 3) : ∃ (_el : (short (R := ℚ) (models i).1 (models i).2).IsElliptic),
    (short (R := ℚ) (models i).1 (models i).2).j = ![16581375, -884736, -32768] i := by
  have el : (short (R := ℚ) (models i).1 (models i).2).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, Δ_of_isShortNF, isUnit_iff_ne_zero]
    fin_cases i <;> norm_num [short, models]
  refine ⟨el, ?_⟩; rw [j_of_isShortNF]; fin_cases i <;> norm_num [short, models]
/-- **Joint Frobenius traces of three rational CM curves through 1024.**
Take the short equations with coefficient pairs $(−595,5586)$, $(−608,5776)$ and $(−9504,365904)$
in that order. Their invariants are $16581375,-884736,-32768$. Excluding $2,3,7,11,19$ leaves
167 common good primes up to 1024. Recording which of the three traces vanish, the eight patterns
occur as follows (count, least prime): none, $16$, $23$; only the third, $21$, $43$; only the
second, $22$, $37$; second and third, $22$, $29$; only the first, $25$, $5$; first and third, $20$,
$17$; first and second, $21$, $31$; all three, $20$, $13$. These are finite point counts, not
limiting densities.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 1, Problem 5(c), p. 6,
<https://math.mit.edu/classes/18.783/2021/ProblemSet1.pdf#page=6>. The joint census, cutoff
and least witnesses are derived here. -/
public theorem three_cm_curves_joint_frobenius_traces_through_1024 :
    let coeffs : Fin 3 → ℤ × ℤ := ![(-595, 5586), (-608, 5776), (-9504, 365904)]
    let W (F : Type) [Field F] (i : Fin 3) : WeierstrassCurve F := ⟨0, 0, 0, (coeffs i).1,
        (coeffs i).2⟩
    let allowed := (List.range 1025).filter (fun p => decide (p.Prime ∧ p∉([2, 3, 7, 11,
        19] : List ℕ)))
    (∀ i, ∃ (_ell : (W ℚ i).IsElliptic), (W ℚ i).j = ![16581375, -884736, -32768] i) ∧
    (∀ (p : ℕ) [Fact p.Prime], (∀ i, (W (ZMod p) i).IsElliptic) ↔ p∉([2, 3, 7, 11, 19] : List ℕ)) ∧
    allowed.length = 167 ∧ ∃ a : ℕ → Fin 3 → ℤ,
      (∀ (p : ℕ) [Fact p.Prime], p ∈ allowed → ∀ i, a p i = (W (ZMod p)
          i).toAffine.frobeniusTrace) ∧
      let bits (p : ℕ) := (if a p 0 = 0 then 4 else 0) + (if a p 1 = 0 then 2 else 0) + (if
          a p 2 = 0 then 1 else 0)
      let bins := (List.range 8).map fun k => allowed.filter fun p => decide (bits p = k)
      bins.map List.length = [16, 21, 22, 22, 25, 20, 21, 20] ∧
      bins.map (fun b => b.head?.getD 0) = [23, 43, 37, 29, 5, 17, 31, 13] ∧
      (bins.map (fun b => let p := b.head?.getD 0; (a p 0, a p 1, a p 2))) =
        [(-8, -4, -9), (12, -1, 0), (-6, 0, 7), (2, 0, 0), (0, -1, -3), (0, -7, 0), (0, 0,
            -5), (0, 0, 0)] := by
  refine ⟨jvalues, fun p _ => allGood p, computed.1, lookup, lookupEq, ?_⟩
  exact computed.2
end MetaMathlibExt
