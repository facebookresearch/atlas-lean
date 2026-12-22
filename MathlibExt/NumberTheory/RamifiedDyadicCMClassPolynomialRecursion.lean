/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomialData
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The ramified dyadic conductor tower for complex multiplication by the square root of minus two
-/

namespace RamifiedClassPolynomial
open Polynomial Finset
private abbrev L (n : ℕ) (j : ℤ) (z : ℤ × ℤ) : Prop :=
  (2 : ℤ) ^ n ∣ z.2 - j * z.1

private def times (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private lemma multRing (n : ℕ) (j : ℤ) (a : ℤ × ℤ) :
    (∀ z, L n j z → L n j (times a z)) ↔ (2 : ℤ) ^ n ∣ a.2 := by
  have cop : IsCoprime ((2 : ℤ) ^ n) (1 + 2 * j ^ 2) := by
    apply IsCoprime.pow_left
    exact ⟨-j ^ 2, 1, by ring⟩
  constructor
  · intro h; have E := h (1, j) (show L n j (1, j) by simp [L])
    change (2 : ℤ) ^ n ∣ a.1 * j + a.2 * 1 - j * (a.1 * 1 - 2 * a.2 * j) at E
    rw [show a.1 * j + a.2 * 1 - j * (a.1 * 1 - 2 * a.2 * j) = (1 + 2 * j ^ 2) * a.2 by
        ring] at E
    exact cop.dvd_of_dvd_mul_left E
  · rintro ⟨u, hu⟩ z ⟨v, hv⟩; change z.2 - j * z.1 = 2 ^ n * v at hv
    refine ⟨a.1 * v + u * (z.1 + 2 * j * z.2), ?_⟩
    change a.1 * z.2 + a.2 * z.1 - j * (a.1 * z.1 - 2 * a.2 * z.2) = _; rw [hu]
    linear_combination a.1 * hv

private lemma primitive (n : ℕ) (j : ℤ) :
    ∃ a b : ℤ, (1 + 2 * j ^ 2) * a + 2 ^ n * b = 1 := by
  have cop : IsCoprime (2 : ℤ) (1 + 2 * j ^ 2) := ⟨-j ^ 2, 1, by ring⟩
  obtain ⟨b, a, h⟩ := cop.pow_left (m := n); exact ⟨a, b, by linear_combination h⟩

private def point (n : ℕ) (j a b : ℤ) : ℤ × ℤ :=
  (a, j * a + 2 ^ n * b)

private lemma children (n : ℕ) (j a b : ℤ) :
    (L (n + 1) j (point n j a b) ↔ 2 ∣ b) ∧
      (L (n + 1) (j + 2 ^ n) (point n j a b) ↔ 2 ∣ b - a) ∧
        (2 ∣ a ↔ ∃ z : ℤ × ℤ, point (n + 1) j a b = (2 * z.1, 2 * z.2) ∧ L n j z) := by
  have nz : (2 : ℤ) ^ n ≠ 0 := by positivity
  constructor
  · change 2 ^ (n + 1) ∣ j * a + 2 ^ n * b - j * a ↔ _
    rw [add_sub_cancel_left, pow_succ, mul_dvd_mul_iff_left nz]
  constructor
  · change 2 ^ (n + 1) ∣ j * a + 2 ^ n * b - (j + 2 ^ n) * a ↔ _
    rw [show j * a + 2 ^ n * b - (j + 2 ^ n) * a = 2 ^ n * (b - a) by ring, pow_succ,
      mul_dvd_mul_iff_left nz]
  · constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u, j * u + 2 ^ n * b), Prod.ext rfl (by dsimp [point]; ring), b, ?_⟩
      dsimp; ring
    · rintro ⟨z, h, _⟩; exact ⟨z.1, congrArg Prod.fst h⟩

private lemma parityLines (E : AddSubgroup (ZMod 2 × ZMod 2)) (idx : E.index = 2) :
    E.carrier = {x | x.1 = 0} ∨ E.carrier = {x | x.2 = 0} ∨ E.carrier = {x | x.1 = x.2} := by
  classical
  let M := ZMod 2 × ZMod 2; let s : Finset M := Finset.univ.filter (fun x => x ∈ E)
  have c : Nat.card E = 2 := by
    have h := E.index_mul_card
    rw [idx, Nat.card_prod, Nat.card_zmod] at h; omega
  have eq : s.card = 2 := by rw [← c, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have mem (x : M) : x ∈ s ↔ x ∈ E := by simp [s]
  have test :
    ∀ t : Finset M,
      t.card = 2 → 0 ∈ t → t = {0, (0, 1)} ∨ t = {0, (1, 0)} ∨ t = {0, (1, 1)} :=
    by decide +kernel
  rcases test s eq ((mem 0).mpr E.zero_mem) with h | h | h
  · left; ext x; change x ∈ E ↔ x.1 = 0; rw [← mem, h]
    exact (by decide : ∀ x : M, x ∈ ({0, (0, 1)} : Finset M) ↔ x.1 = 0) _
  · right; left; ext x; change x ∈ E ↔ x.2 = 0; rw [← mem, h]
    exact (by decide : ∀ x : M, x ∈ ({0, (1, 0)} : Finset M) ↔ x.2 = 0) _
  · right; right; ext x; change x ∈ E ↔ x.1 = x.2; rw [← mem, h]
    exact (by decide : ∀ x : M, x ∈ ({0, (1, 1)} : Finset M) ↔ x.1 = x.2) _

private abbrev K :=
  ℂ

private noncomputable abbrev phi {R : Type*} [CommRing R] (x : R) : R[X] :=
  X ^ 3 + C (-x ^ 2 + 1488 * x - 162000) * X ^ 2 +
      C (1488 * x ^ 2 + 40773375 * x + 8748000000) * X +
    C (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000)

private lemma degTwo {R : Type*} [CommRing R] (x : R) : (phi x).natDegree ≤ 3 := by
  dsimp [phi]; compute_degree!

private lemma swap (z : K) : (phi (X : K[X])).eval (C z) = phi z := by
  dsimp [phi]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]; ring

private lemma root (x : ℝ) (diag : (phi x).eval x = 0) (large : 1728 < x) : x = 8000 := by
  simp only [phi, eval_add, eval_mul, eval_pow, eval_X, eval_C] at diag
  have h : (x - 1728) * (x - 8000) * (x + 3375) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) -diag
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h <;> linarith
  · have e := sq_eq_zero_iff.mp h; linarith

private lemma bottom :
    phi (8000 : K) = (X - C 8000) * (X ^ 2 - C 52250000 * X + C 12167000000) := by
  dsimp [phi]; norm_num [map_ofNat]; ring

private noncomputable abbrev HP (s : ℕ) (j : ℕ → K) : K[X] :=
  ∏ i ∈ range s, (X - C (j i))

private lemma degree (s : ℕ) (j : ℕ → K) : (HP s j).natDegree = s := by
  rw [HP, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp

private lemma res (s : ℕ) (j : ℕ → K) :
    ((HP s j).map C).resultant (phi (X : K[X])) s 3 = ∏ i ∈ range s, phi (j i) := by
  classical
  let f (x : ℕ) : K[X][X] := X - C (C (j x))
  have e : (HP s j).map C = ∏ x ∈ range s, f x := by
    change mapRingHom C _ = _
    rw [HP, map_prod]; apply prod_congr rfl; intro i _; simp [f]
  have deg : (∏ x ∈ range s, f x).natDegree = s := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (show (f i).Monic from monic_X_sub_C _))]
    simp [f]
  rw [e]
  have eq :=
    resultant_prod_left (range s) f (phi (X : K[X])) 3
      (by
        apply prod_ne_zero_iff.mpr; intro i _
        rw [(show (f i).Monic from monic_X_sub_C _).leadingCoeff]; exact one_ne_zero)
      (degTwo _)
  rw [deg] at eq; refine eq.trans ?_; apply prod_congr rfl; intro i _
  change (X - C (C (j i))).resultant _ (X - C (C (j i))).natDegree 3 = _
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (degTwo _), swap]

private abbrev V :=
  ℤ × ℤ

private def sub (n : ℕ) (j : ℤ) (i : Fin 3) : V → Prop := fun z =>
  ∃ a b : ℤ,
    z = point n j a b ∧ (if i = 0 then 2 ∣ a else if i = 1 then 2 ∣ b else 2 ∣ b - a)

private def scale (A : V → Prop) : V → Prop := fun z => ∃ w, A w ∧ z = (2 * w.1, 2 * w.2)

private lemma coords (n : ℕ) (j : ℤ) (z : V) : L n j z ↔ ∃ a b : ℤ, z = point n j a b := by
  constructor
  · rintro ⟨b, h⟩; refine ⟨z.1, b, Prod.ext rfl ?_⟩; change z.2 = j * z.1 + 2 ^ n * b
    change z.2 - j * z.1 = 2 ^ n * b at h; omega
  · rintro ⟨a, b, rfl⟩; exact ⟨b, by dsimp [point]; ring⟩

private lemma sides (n : ℕ) (j : ℤ) :
    sub n j 1 = L (n + 1) j ∧ sub n j 2 = L (n + 1) (j + 2 ^ n) := by
  constructor
  · ext z; constructor
    · rintro ⟨a, b, rfl, h⟩; exact (children n j a b).1.mpr h
    · intro h; obtain ⟨a, b, rfl⟩ := (coords _ _ _).mp h
      exact ⟨a, 2 * b, Prod.ext rfl (by dsimp [point]; ring), b, rfl⟩
  · ext z; constructor
    · rintro ⟨a, b, rfl, h⟩; exact (children n j a b).2.1.mpr h
    · intro h; obtain ⟨a, b, rfl⟩ := (coords _ _ _).mp h
      exact ⟨a, a + 2 * b, Prod.ext rfl (by dsimp [point]; ring), b, by simp⟩

private lemma back (n : ℕ) (j : ℤ) : sub (n + 1) j 0 = scale (L n j) := by
  ext z; constructor
  · rintro ⟨a, b, rfl, h⟩; obtain ⟨w, eq, mem⟩ := (children n j a b).2.2.mp h
    exact ⟨w, mem, eq⟩
  · rintro ⟨z, h, rfl⟩; obtain ⟨a, b, rfl⟩ := (coords _ _ _).mp h
    exact ⟨2 * a, b, Prod.ext rfl (by dsimp [point]; ring), a, rfl⟩

private lemma horizontal : sub 0 0 0 = (fun z => ∃ w : V, z = (-2 * w.2, w.1)) := by
  ext z; constructor
  · rintro ⟨a, b, rfl, h⟩; obtain ⟨u, rfl⟩ := (show 2 ∣ a from h)
    exact ⟨(b, -u), by dsimp [point]; ring_nf⟩
  · rintro ⟨w, rfl⟩; exact ⟨-2 * w.2, w.1, by simp [point], -w.2, by ring⟩

private lemma period (n : ℕ) (j : ℤ) : L n (j + 2 ^ n) = L n j := by
  funext z
  apply propext; change _ ∣ z.2 - (j + 2 ^ n) * z.1 ↔ _
  rw [show z.2 - (j + 2 ^ n) * z.1 = z.2 - j * z.1 - 2 ^ n * z.1 by ring,
    dvd_sub_left (dvd_mul_right _ _)]

private lemma labels (n : ℕ) (j l : ℤ) : L n j = L n l ↔ (2 : ℤ) ^ n ∣ j - l := by
  constructor
  · intro eq; have mem : L n j (1, j) := by simp [L]
    rw [eq] at mem; simpa only [L, mul_one] using mem
  · rintro ⟨b, h⟩; funext z; apply propext; change (2 : ℤ) ^ n ∣ z.2 - j * z.1 ↔ _
    rw [show z.2 - j * z.1 = z.2 - l * z.1 - (2 ^ n * b) * z.1 by rw [← h]; ring,
      dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)]

private lemma tower (J : (V → Prop) → K) (sc : ∀ A, J (scale A) = J A)
    (hor : J (fun z => ∃ w : V, z = (-2 * w.2, w.1)) = J (L 0 0)) (x : ℝ)
    (large : 1728 < x) (base : J (L 0 0) = x)
    (cm : ∀ n j, phi (J (L n j)) = ∏ i : Fin 3, (X - C (J (sub n j i)))) :
    let H (n : ℕ) := HP (2 ^ n) (fun j => J (L n j))
    J (L 0 0) = 8000 ∧
      H 1 = X ^ 2 - C 52250000 * X + C 12167000000 ∧
        ∀ n,
          ((H (n + 1)).map C).resultant (phi (X : K[X])) (2 ^ (n + 1)) 3 =
            H (n + 2) * (H n) ^ 2 := by
  intro H; let v (n j : ℕ) := J (L n j); let g (n j : ℕ) : K[X] := X - C (v n j)
  have bottomF := cm 0 0
  rw [Fin.prod_univ_three, horizontal, hor, (sides 0 0).1, (sides 0 0).2,
    base] at bottomF
  have zero := congrArg (fun P : K[X] => P.eval (x : K)) bottomF
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at zero
  have diag : (phi x).eval x = 0 := by
    simpa only [phi, eval_add, eval_mul, eval_pow, eval_C, eval_X] using
      (show (phi x).eval x = 0 by
        apply Complex.ofReal_injective
        simp only [phi, eval_add, eval_mul, eval_pow, eval_C, eval_X, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow,
          Complex.ofReal_ofNat, Complex.ofReal_zero]
        simpa only [phi, eval_add, eval_mul, eval_pow, eval_C, eval_X] using zero)
  have xb := root x diag large; have bot : J (L 0 0) = 8000 := by rw [base, xb]; norm_num
  have h1 : phi (8000 : K) = (X - C 8000) * H 1 := by
    rw [← bot]
    change _ = (X - C _) * ∏ i ∈ range 2, g 1 i
    rw [cm, Fin.prod_univ_three, horizontal, hor, (sides 0 0).1, (sides 0 0).2]
    simp [g, v, prod_range_succ, mul_assoc]
  have periodV (n j : ℕ) : g n (2 ^ n + j) = g n j := by
    dsimp [g, v]
    rw [add_comm, period]
  have loc (n j : ℕ) :
    phi (v (n + 1) j) = g n j * (g (n + 2) j * g (n + 2) (2 ^ (n + 1) + j)) := by
    rw [show phi (v (n + 1) j) = _ from cm _ _, Fin.prod_univ_three, back, sc,
      (sides ..).1, (sides ..).2]
    simp only [g, v, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [add_comm ((j : ℕ) : ℤ)]; ring
  refine ⟨bot, mul_left_cancel₀ (X_sub_C_ne_zero _) (h1.symm.trans bottom), ?_⟩; intro n
  rw [show H (n + 1) = _ from rfl, res]
  change (∏ j ∈ range (2 ^ (n + 1)), phi (v (n + 1) j)) = _; simp_rw [loc]
  rw [prod_mul_distrib, prod_mul_distrib]
  have hdown :
    H (n + 2) =
      (∏ j ∈ range (2 ^ (n + 1)), g (n + 2) j) *
        (∏ j ∈ range (2 ^ (n + 1)), g (n + 2) (2 ^ (n + 1) + j)) := by
    change (∏ j ∈ range (2 ^ (n + 2)), g _ j) = _
    rw [show 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) by ring, prod_range_add]
  have hup : (∏ j ∈ range (2 ^ (n + 1)), g n j) = (H n) ^ 2 := by
    change _ = (∏ j ∈ range (2 ^ n), g n j) ^ 2
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, prod_range_add]; simp_rw [periodV]; ring
  rw [hdown, hup]; ring

private lemma analyticBound : 1728 < Real.exp (2 * Real.pi * Real.sqrt 2) := by
  have s : 4 / 3 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have e : 8 ≤ 2 * Real.pi * Real.sqrt 2 := by
    nlinarith [Real.pi_gt_three,
      mul_pos (sub_pos.mpr Real.pi_gt_three)
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr e)
  have ex : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
  have eq : Real.exp 8 = (Real.exp 1) ^ 8 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 8
  rw [eq]; exact lt_trans (by norm_num) ex

/--
**Ring-class polynomials in the dyadic conductor tower above discriminant minus eight.**
Let the polynomial at depth $n$ have as roots the singular moduli for the order
of conductor $2^n$ in the field generated by the square root of minus two.
The initial modulus is 8000. The first polynomial above it is
$X^2-52250000X+12167000000$. At each positive depth the resultant with the
symmetric level-two modular polynomial is the next polynomial times the
square of the preceding one. At depth zero the factor for the horizontal
self-isogeny is single, not double. The degrees of the levels are $2^n$.

Use the complex multiplication identification by proper lattices. In coordinates
on the maximal order the lattices are given by $y\equiv jx$ modulo $2^n$.
They extend to the unit ideal in the maximal order, which has class number one
and only the units $1,-1$; use the order class-number formula to identify the
resulting distinct classes with the whole level. The multiplier rings and the primitivity of these
lattices are checked in these coordinates. Use invariance of the modular value under homothety and
the level-two equation, whose three factors correspond to the three index-two sublattices. At the
initial rectangular lattice use the real Fourier lower bound by the inverse of the positive nome.
The resulting diagonal root is selected by this bound.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=90),
Theorem 6.1 and Example 6.2, pp. 88–90; Remark 12.5 and Proposition 12.6,
p. 123, and Theorem 12.18, p. 126. The dyadic polynomial recursion is a
deduction from the modular equation and lattice description. -/
public theorem ramified_dyadic_cm_class_polynomial_recursion :
    let V := ℤ × ℤ
    let L (n : ℕ) (j : ℤ) (z : V) := (2 : ℤ) ^ n ∣ z.2 - j * z.1
    let prod (a b : V) : V := (a.1 * b.1 - 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    let point (n : ℕ) (j a b : ℤ) : V := (a, j * a + 2 ^ n * b)
    let sub (n : ℕ) (j : ℤ) (i : Fin 3) (z : V) :=
      ∃ a b : ℤ,
        z = point n j a b ∧ (if i = 0 then 2 ∣ a else if i = 1 then 2 ∣ b else 2 ∣ b - a)
    let Φ {R : Type} [CommRing R] (x : R) : R[X] :=
      X ^ 3 + C (-x ^ 2 + 1488 * x - 162000) * X ^ 2 +
          C (1488 * x ^ 2 + 40773375 * x + 8748000000) * X +
        C (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000)
    (∀ (n : ℕ) (j : ℤ) (a : V), (∀ z, L n j z → L n j (prod a z)) ↔ (2 : ℤ) ^ n ∣ a.2) ∧
      (∀ n j, ∃ a b : ℤ, (1 + 2 * j ^ 2) * a + 2 ^ n * b = 1) ∧
        (∀ n j l, L n j = L n l ↔ (2 : ℤ) ^ n ∣ j - l) ∧
          (∀ E : AddSubgroup (ZMod 2 × ZMod 2),
              E.index = 2 →
                E.carrier = {z | z.1 = 0} ∨
                  E.carrier = {z | z.2 = 0} ∨ E.carrier = {z | z.1 = z.2}) ∧
            ∀ (J : (V → Prop) → ℂ) (x : ℝ),
              (∀ A, J (fun z => ∃ w, A w ∧ z = (2 * w.1, 2 * w.2)) = J A) →
                J (fun z => ∃ w : V, z = (-2 * w.2, w.1)) = J (L 0 0) →
                  J (L 0 0) = x →
                    Real.exp (2 * Real.pi * Real.sqrt 2) ≤ x →
                      (∀ n j, Φ (J (L n j)) = ∏ i : Fin 3, (X - C (J (sub n j i)))) →
                        let H (n : ℕ) : ℂ[X] := ∏ j ∈ range (2 ^ n), (X - C (J (L n j)))
                        J (L 0 0) = 8000 ∧
                          H 1 = X ^ 2 - C 52250000 * X + C 12167000000 ∧
                            (∀ n, (H n).natDegree = 2 ^ n) ∧
                              (∀ n,
                                ((H (n + 1)).map C).resultant (Φ (X : ℂ[X])) (2 ^ (n + 1))
                                    3 =
                                  H (n + 2) * (H n) ^ 2) := by
  intro V L prod point sub Φ; refine ⟨multRing, primitive, labels, parityLines, ?_⟩
  intro J x sc hor base bound cm H
  obtain ⟨a, b, h⟩ := tower J sc hor x (analyticBound.trans_le bound) base cm
  exact ⟨a, b, fun n => degree _ _, h⟩


end RamifiedClassPolynomial
