/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.SLTwoZModSurjective
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
# A mixed congruence cover of the level-eight and level-three curves
-/

namespace ModularCosetSurface
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
private abbrev R :=
  ZMod 8

private abbrev k :=
  ZMod 3

private abbrev P :=
  ZMod 8 ⊕ Fin 4

private abbrev Q :=
  Fin 4 × ZMod 3

private def row : P → R × R
  | .inl d => (1, d)
  | .inr i => (2 * i.val, 1)

private def code (c d : R) : P :=
  if c.val % 2 = 1 then .inl (c * d)
  else .inr ⟨(c * d).val / 2, by have h : (c * d).val < 8 := (c * d).isLt; omega⟩

private def line (a b : k) : Fin 4 :=
  if a = 0 then 3 else ⟨(a * b).val, by have h : (a * b).val < 3 := (a * b).isLt; omega⟩

private def tag (a b c d : k) : Q :=
  (line a b, if a = 0 then b * d else a * c)

private def A8 (i : P) : SL(2, R) :=
  match i with
  | .inl d => ⟨!![0, -1; 1, d], by simp [Matrix.det_fin_two_of]⟩
  | .inr i => ⟨!![1, 0; 2 * i.val, 1], by simp [Matrix.det_fin_two_of]⟩

private def A3 (i : Q) : SL(2, k) :=
  if i.1 = 3 then ⟨!![0, 1; -1, i.2], by simp [Matrix.det_fin_two_of]⟩
  else
    let b : k := i.1.val
    ⟨!![1, b; i.2, 1 + b * i.2], by simp [Matrix.det_fin_two_of]⟩

private def label8 (a : SL(2, R)) : P :=
  code (a 1 0) (a 1 1)

private def label3 (a : SL(2, k)) : Q :=
  tag (a 0 0) (a 0 1) (a 1 0) (a 1 1)

private lemma canonical : (∀ i : P, label8 (A8 i) = i) ∧ (∀ i : Q, label3 (A3 i) = i) :=
  by decide +kernel

private abbrev red (n : ℕ) : SL(2, ℤ) →* SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

private def both (g : SL(2, ℤ)) : P × Q :=
  (label8 (red 8 g), label3 (red 3 g))

private lemma lift (x : SL(2, R)) (y : SL(2, k)) :
    ∃ g : SL(2, ℤ), red 8 g = x ∧ red 3 g = y := by
  let φ : ZMod 24 ≃+* R × k := ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)
  let z : Matrix (Fin 2) (Fin 2) (ZMod 24) := fun i j => φ.symm (x i j, y i j)
  let Z : SL(2, ZMod 24) :=
    ⟨z, by
      apply φ.injective; rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one]
      simp only [z, φ.apply_symm_apply]
      apply Prod.ext <;>
        first
        | exact (Matrix.det_fin_two x.val).symm.trans x.property
        | exact (Matrix.det_fin_two y.val).symm.trans y.property⟩
  obtain ⟨g, h⟩ := Matrix.SpecialLinearGroup.map_intCastRingHom_zmod_surjective 24 Z
  refine ⟨g, ?_, ?_⟩
  all_goals
    ext i j; have e := congrArg (fun a : SL(2, ZMod 24) => φ (a i j)) h
    change φ ((g i j : ℤ) : ZMod 24) = φ (φ.symm (x i j, y i j)) at e
    rw [map_intCast, φ.apply_symm_apply] at e
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

private lemma onto : Function.Surjective both := by
  rintro ⟨i, j⟩
  obtain ⟨g, h, l⟩ := lift (A8 i) (A3 j)
  exact
    ⟨g, by
      change (label8 (red 8 g), label3 (red 3 g)) = _
      rw [h, l, canonical.1, canonical.2]⟩

private lemma wedge (a b c d : R) (p : a.val % 2 = 1 ∨ b.val % 2 = 1)
    (q : c.val % 2 = 1 ∨ d.val % 2 = 1) : code a b = code c d ↔ a * d - b * c = 0 :=
  (by decide +kernel :
      ∀ a b c d : R,
        (a.val % 2 = 1 ∨ b.val % 2 = 1) →
          (c.val % 2 = 1 ∨ d.val % 2 = 1) → (code a b = code c d ↔ a * d - b * c = 0))
    a b c d p q

private lemma prim (g : SL(2, R)) : (g 1 0).val % 2 = 1 ∨ (g 1 1).val % 2 = 1 := by
  have det := g.prop; rw [Matrix.det_fin_two] at det
  exact
    (by decide +kernel : ∀ a b c d : R, a * d - b * c = 1 → c.val % 2 = 1 ∨ d.val % 2 = 1)
      _ _ _ _ det

private lemma signed (g h : SL(2, k)) : label3 g = label3 h ↔ g = h ∨ g = -h := by
  have det (g : SL(2, k)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.prop
  have chart (g : SL(2, k)) : g = A3 (label3 g) ∨ g = -(A3 (label3 g)) := by
    let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
    have ch :=
      (by decide +kernel :
          ∀ a b c d : k,
            a * d - b * c = 1 →
              let m := A3 (tag a b c d)
              (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) k) = m.val ∨
                !![a, b; c, d] = -m.val)
        a b c d (det g)
    have eq : g.val = !![a, b; c, d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rcases ch with h | h
    · exact Or.inl (Subtype.ext (eq.trans h))
    · exact Or.inr (Subtype.ext (eq.trans h))
  constructor
  · intro e; have hg := chart g; rw [e] at hg; let a := A3 (label3 h)
    change g = a ∨ g = -a at hg; have hh : h = a ∨ h = -a := chart h
    rcases hg with hg | hg <;> rcases hh with hh | hh <;>
      first
      | exact Or.inl (hg.trans hh.symm)
      | exact Or.inr (hg.trans (congrArg Neg.neg hh).symm)
      |
        exact
          Or.inr
            (by
              calc
                g = a := hg
                _ = -h := by rw [hh, neg_neg])
  · rintro (rfl | rfl)
    · rfl
    · change tag (-(h 0 0)) (-(h 0 1)) (-(h 1 0)) (-(h 1 1)) = _
      exact (by decide : ∀ a b c d : k, tag (-a) (-b) (-c) (-d) = tag a b c d) _ _ _ _

private lemma same (g h : SL(2, ℤ)) :
    both g = both h ↔
      ((g * h⁻¹) 1 0 : R) = 0 ∧ (red 3 (g * h⁻¹) = 1 ∨ red 3 (g * h⁻¹) = -1) := by
  rw [show
      both g = both h ↔
        label8 (red 8 g) = label8 (red 8 h) ∧ label3 (red 3 g) = label3 (red 3 h)
      from
      ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩,
    signed]
  apply and_congr
  · rw [label8, label8, wedge _ _ _ _ (prim _) (prim _)]
    change _ ↔ (red 8 (g * h⁻¹)) 1 0 = 0; rw [map_mul, map_inv]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ring_nf
  · rw [map_mul, map_inv]; constructor
    · rintro (e | e) <;> rw [e] <;> simp
    · rintro (e | e)
      · exact Or.inl (mul_inv_eq_one.mp e)
      · right
        calc
          _ = (red 3 g * (red 3 h)⁻¹) * red 3 h := by group
          _ = -red 3 h := by rw [e]; simp

private def w : P → ℕ
  | .inl _ => 8
  | .inr j => if j.val % 2 = 0 then 1 else 2

private def width (i : P) : ℕ :=
  3 * w i

private lemma translate (g : SL(2, ℤ)) (m : ℕ) :
    both (g * T ^ m) = both g ↔ width (both g).1 ∣ m := by
  let M := g.val
  have z :
    ((g * T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g 0 0, g 0 1 + g 0 0 * m; g 1 0, g 1 1 + g 1 0 * m] := by
    rw [coe_mul, ← zpow_natCast, coe_T_zpow]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have at8 :
    label8 (red 8 (g * T ^ m)) = code (g 1 0 : R) ((g 1 1 : R) + (g 1 0 : R) * m) := by
    change code (((g * T ^ m) 1 0 : ℤ) : R) (((g * T ^ m) 1 1 : ℤ) : R) = _
    simp only [z, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have at3 :
    label3 (red 3 (g * T ^ m)) =
      tag (g 0 0 : k) ((g 0 1 : k) + (g 0 0 : k) * m) (g 1 0 : k)
        ((g 1 1 : k) + (g 1 0 : k) * m) := by
    unfold label3
    change
      tag (((g * T ^ m) 0 0 : ℤ) : k) (((g * T ^ m) 0 1 : ℤ) : k)
          (((g * T ^ m) 1 0 : ℤ) : k) (((g * T ^ m) 1 1 : ℤ) : k) =
        _
    simp only [z, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have J (a b c d : k) (det : a * d - b * c = 1) (r : k) :
    tag a (b + a * r) c (d + c * r) = tag a b c d ↔ r = 0 :=
    (by decide +kernel :
        ∀ a b c d r : k,
          a * d - b * c = 1 → (tag a (b + a * r) c (d + c * r) = tag a b c d ↔ r = 0))
      a b c d r det
  have E (c d r : R) (prim : c.val % 2 = 1 ∨ d.val % 2 = 1) :
    code c (d + c * r) = code c d ↔ w (code c d) ∣ r.val :=
    (by decide +kernel :
        ∀ c d r : R,
          c.val % 2 = 1 ∨ d.val % 2 = 1 →
            (code c (d + c * r) = code c d ↔ w (code c d) ∣ r.val))
      c d r prim
  let c : R := g 1 0; let d : R := g 1 1; let v := w (code c d)
  have dvd : v ∣ 8 := (by decide : ∀ i : P, w i ∣ 8) _
  have cop : Nat.Coprime 3 v := (by decide : ∀ i : P, Nat.Coprime 3 (w i)) _
  have det := (red 3 g).prop; rw [Matrix.det_fin_two] at det
  change (g 0 0 : k) * (g 1 1 : k) - (g 0 1 : k) * (g 1 0 : k) = 1 at det
  change (_, _) = (label8 (red 8 g), label3 (red 3 g)) ↔ _; rw [Prod.mk.injEq, at8, at3]
  change
    (code c (d + c * m) = code c d ∧
        tag (g 0 0 : k) ((g 0 1 : k) + (g 0 0 : k) * m) (g 1 0 : k)
            ((g 1 1 : k) + (g 1 0 : k) * m) =
          tag (g 0 0 : k) (g 0 1 : k) (g 1 0 : k) (g 1 1 : k)) ↔
      3 * v ∣ m
  rw [E c d _ (prim (red 8 g)), J _ _ _ _ det, ZMod.natCast_eq_zero_iff, ZMod.val_natCast,
    Nat.dvd_mod_iff dvd]
  exact
    ⟨fun h => cop.mul_dvd_of_dvd_of_dvd h.2 h.1, fun h =>
      ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩⟩

private def point (j : Fin 4) : k × k :=
  if j = 3 then (0, 1) else (1, j.val)

private def act (g : SL(2, k)) (j : Fin 4) : Fin 4 :=
  let p := point j
  line (g 0 0 * p.1 + g 0 1 * p.2) (g 1 0 * p.1 + g 1 1 * p.2)

private def inverse (j : Q) : Q :=
  let m := A3 j
  tag (m 1 1) (-(m 0 1)) (-(m 1 0)) (m 0 0)

private def prod (i j : Q) : Q :=
  label3 (A3 i * A3 j)

private def perm (j : Q) : Equiv.Perm (Fin 4) :=
  { toFun := act (A3 j), invFun := act (A3 (inverse j)),
    left_inv :=
      (by decide +kernel :
          ∀ j : Q, Function.LeftInverse (act (A3 (inverse j))) (act (A3 j)))
        j,
    right_inv :=
      (by decide +kernel :
          ∀ j : Q, Function.RightInverse (act (A3 (inverse j))) (act (A3 j)))
        j }

private lemma deck :
    ∃ e : Q ≃ alternatingGroup (Fin 4), ∀ i j, e (prod i j) = e i * e j := by
  let f (j : Q) : alternatingGroup (Fin 4) :=
    ⟨perm j,
      (show perm j ∈ alternatingGroup (Fin 4) from
        (by decide +kernel : ∀ j : Q, Equiv.Perm.sign (perm j) = 1) j)⟩
  have inj : Function.Injective f := by
    intro i j h
    exact
      (by decide +kernel : ∀ i j : Q, (∀ x : Fin 4, perm i x = perm j x) → i = j) i j
        (fun x => congrArg (fun g : alternatingGroup (Fin 4) => g.val x) h)
  have card : Nat.card (alternatingGroup (Fin 4)) ≤ Nat.card Q := by
    rw [nat_card_alternatingGroup, Nat.card_prod, Nat.card_fin, Nat.card_zmod]; decide
  refine ⟨Equiv.ofBijective f (inj.bijective_of_nat_card_le card), ?_⟩; intro i j
  apply Subtype.ext; apply Equiv.ext
  exact
    (by decide +kernel : ∀ i j : Q, ∀ x : Fin 4, perm (prod i j) x = perm i (perm j x)) i
      j

private lemma nofix (g : SL(2, ℤ)) (a : SL(2, ℤ)) (h : red 3 a ≠ 1 ∧ red 3 a ≠ -1) :
    both (g * a) ≠ both g := by
  intro t; have e := congrArg Prod.snd t
  change label3 (red 3 (g * a)) = label3 (red 3 g) at e; rw [signed, map_mul] at e
  rcases e with e | e
  · exact h.1 (mul_left_cancel (e.trans (mul_one _).symm))
  · exact h.2 (mul_left_cancel (e.trans (by simp : -(red 3 g) = red 3 g * -1)))

private lemma deckProd (g h : SL(2, k)) : label3 (g * h) = prod (label3 g) (label3 h) := by
  have rep (x : SL(2, k)) : x = A3 (label3 x) ∨ x = -A3 (label3 x) :=
    (signed ..).mp (canonical.2 _).symm
  let a := A3 (label3 g); let b := A3 (label3 h); change label3 (g * h) = label3 (a * b)
  rw [signed]
  rcases (show g = a ∨ g = -a from rep g) with e | e <;>
        rcases (show h = b ∨ h = -b from rep h) with f | f <;>
      rw [e, f] <;>
    simp

/-- **The genus-five surface of mixed levels eight and three.** Take the intersection
of the level-eight upper triangular congruence subgroup and the principal
level-three group, viewed modulo the central sign. Its tiles are classified by a point $(c:d)$ of
the projective line over $\mathbb Z/8$ and a determinant-one matrix modulo three up to sign. All 144
pairs occur. Neither elliptic generator fixes a tile. Translation has four cycles of length 24, four
of length six and eight of length three, giving sixteen cusps and genus five by the modular-curve
genus formula.

Use the usual identification of cosets with fundamental tiles, translation
cycles with cusps, and relative widths with local degrees. Above the four
cusps at level eight every relative width is three. Over each cusp of the
principal level-three curve the relative widths are eight, two, one and one.
The cover of the level-eight curve is regular: its level-three factor acts
by left multiplication, as the alternating group on four projective points.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=37),
Propositions 2.16–2.17, Theorem 2.22, Example 2.23 and Exercise 2.24,
pp. 34–39; also §6, pp. 87–88. The mixed intersection and its two projections
are deductions from these descriptions. -/
public theorem mixed_level_eight_and_three_coset_surface :
    let P := ZMod 8 ⊕ Fin 4
    let Q := Fin 4 × ZMod 3
    let w : P → ℕ := fun x =>
      match x with
      | .inl _ => 8
      | .inr j => if j.val % 2 = 0 then 1 else 2
    ∃ (tiles : SL(2, ℤ) → P × Q) (e : Q ≃ alternatingGroup (Fin 4)),
      Function.Surjective tiles ∧
        (∀ g h : SL(2, ℤ),
            tiles g = tiles h ↔
              ((g * h⁻¹) 1 0 : ZMod 8) = 0 ∧
                (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) (g * h⁻¹) = 1 ∨
                  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) (g * h⁻¹) =
                    -1)) ∧
          (∀ g h : SL(2, ℤ), e (tiles (g * h)).2 = e (tiles g).2 * e (tiles h).2) ∧
            (∀ g, tiles (g * S) ≠ tiles g ∧ tiles (g * (S * T)) ≠ tiles g) ∧
              (∀ g m, tiles (g * T ^ m) = tiles g ↔ 3 * w (tiles g).1 ∣ m) ∧
                Nat.card (P × Q) = 144 ∧
                  (Nat.card { v : P × Q // 3 * w v.1 = 24 } / 24 = 4 ∧
                      Nat.card { v : P × Q // 3 * w v.1 = 6 } / 6 = 4 ∧
                        Nat.card { v : P × Q // 3 * w v.1 = 3 } / 3 = 8) ∧
                    (∀ x : P, (3 * w x) / w x = 3) ∧
                      (Nat.card { x : P // w x = 8 } / 8 = 1 ∧
                          Nat.card { x : P // w x = 2 } / 2 = 1 ∧
                            Nat.card { x : P // w x = 1 } = 2) ∧
                        ∀ g : ℕ, 12 * g + 6 * (4 + 4 + 8) = 12 + 144 → g = 5 := by
  intro P Q w; obtain ⟨e, mul⟩ := deck
  refine ⟨both, e, onto, same, ?_, ?_, translate, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h; change e (label3 (red 3 (g * h))) = _; rw [map_mul, deckProd, mul]; rfl
  · intro g; exact ⟨nofix g S (by decide +kernel), nofix g (S * T) (by decide +kernel)⟩
  · change Nat.card ((ZMod 8 ⊕ Fin 4) × (Fin 4 × ZMod 3)) = 144
    rw [Nat.card_prod, Nat.card_sum, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
      Nat.card_fin]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · decide +kernel
  · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · omega


end ModularCosetSurface
