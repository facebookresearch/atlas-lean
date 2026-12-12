/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! # Half powers in the four-factor Chernick family -/
namespace MetaMathlibExt
namespace ChernickSigns
open Finset
private abbrev J :=
  Fin 4

private def q (k : ℕ) : J → ℕ :=
  ![6 * k + 1, 12 * k + 1, 18 * k + 1, 36 * k + 1]

private abbrev N (k : ℕ) :=
  ∏ i : J, q k i

private abbrev U (k : ℕ) :=
  (ZMod (N k))ˣ

private abbrev V :=
  J → ℤˣ

private def chosen (k : ℕ) (i : J) : Prop :=
  k % 2 = 1 ∧ (i = 1 ∨ i = 3)

private instance decChosen (k : ℕ) (i : J) : Decidable (chosen k i) := by
  unfold chosen;
  infer_instance

private def pat (k : ℕ) (s : V) : Prop :=
  ∀ i : J, (if chosen k i then s i else 1) = ∏ j : J, s j

private lemma patternCard (k : ℕ) :
    Nat.card { s : V // pat k s } = (if k % 2 = 0 then 8 else 2) := by
  have card (par : Bool) :
    Nat.card
        { s : V //
          ∀ i : J, (if par = true ∧ (i = 1 ∨ i = 3) then s i else 1) = ∏ j : J, s j } =
      (if par then 2 else 8) :=
    by cases par <;> rw [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide +kernel
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simpa [pat, chosen, h] using card false
  · simpa [pat, chosen, h] using card true

private lemma signature {p : ℕ} [Fact p.Prime] (h : 2 < p) :
    Function.Surjective (Units.map (quadraticChar (ZMod p)).toMonoidHom) := by
  intro v; rcases Int.units_eq_one_or v with rfl | rfl
  · exact ⟨1, map_one _⟩
  · obtain ⟨a, H⟩ :=
      quadraticChar_exists_neg_one' (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega);
    exact ⟨a, Units.ext H⟩

private lemma fiberCount {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] (s : A →* B)
    (S : Function.Surjective s) (p : B → Prop) :
    Nat.card { a : A // p (s a) } = Nat.card { b : B // p b } * Nat.card s.ker := by
  classical
  let f : { a : A // p (s a) } → { b : B // p b } := fun a ↦ ⟨s a, a.prop⟩
  let _ := Fintype.ofFinite { b : B // p b }
  have c (b : { b : B // p b }) : Nat.card { a // f a = b } = Nat.card s.ker := by
    obtain ⟨v, V⟩ := S b.val;
    let e : { a // f a = b } ≃ { a : A // s a = b.val } :=
      { toFun := fun a ↦ ⟨a.val.val, congrArg Subtype.val a.prop⟩,
        invFun := fun a ↦ ⟨⟨a.val, by rw [a.prop]; exact b.prop⟩, Subtype.ext a.prop⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, ← V]; exact Nat.card_congr (s.fiberEquivKer v)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]; simp_rw [c];
  simp [Nat.card_eq_fintype_card]

private lemma cop {k : ℕ} (K : 0 < k) (P : ∀ i, (q k i).Prime) :
    Pairwise (Function.onFun Nat.Coprime (q k)) := by
  intro i j h;
  apply (Nat.coprime_primes (P _) (P _)).mpr;
  fin_cases i <;> fin_cases j <;> simp_all [q] <;> omega

private lemma qgt {k : ℕ} (K : 0 < k) (i : J) : 2 < q k i := by
  fin_cases i <;> simp [q] <;> omega

private abbrev hnum (k : ℕ) :=
  36 * k ^ 2 + 11 * k + 1 + (6 * k + 1) * (12 * k + 1) * (18 * k + 1)

private def coef : J → ℕ :=
  ![6, 3, 2, 1]

private lemma expEq (k : ℕ) (i : J) : (N k - 1) / 2 = (q k i / 2) * (coef i * hnum k) := by
  have e : N k = 2 * ((18 * k) * hnum k) + 1 := by simp [N, q, Fin.prod_univ_four, hnum]; ring
  rw [e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)];
  have L (t : ℕ) : ((2 * t) * k + 1) / 2 = t * k := by rw [mul_assoc]; omega
  fin_cases i <;> dsimp [q, coef] <;>
    first
    | rw [show (6 * k + 1) / 2 = 3 * k from L 3]; ring
    | rw [show (12 * k + 1) / 2 = 6 * k from L 6]; ring
    | rw [show (18 * k + 1) / 2 = 9 * k from L 9]; ring
    | rw [show (36 * k + 1) / 2 = 18 * k from L 18]; ring

private lemma signs (k : ℕ) (i : J) (v : ℤˣ) :
    v ^ (coef i * hnum k) = (if chosen k i then v else 1) := by
  rw [pow_eq_pow_mod _ (Int.units_sq v)];
  have h : hnum k % 2 = k % 2 := by
    simp [hnum, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; omega
  fin_cases i <;> dsimp [coef, chosen] <;> rw [Nat.mul_mod, h] <;>
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
    simp [h]

private lemma eval {k : ℕ} (P : ∀ i, (q k i).Prime) (i : J) (a : ℤ) (v : ℤˣ)
    (hv : jacobiSym a (q k i) = v.val) :
    (a : ZMod (q k i)) ^ ((N k - 1) / 2) = ((if chosen k i then v else 1 : ℤˣ) : ℤ) := by
  let p := q k i; have : Fact p.Prime := ⟨P i⟩; have T := legendreSym.eq_pow p a;
  rw [jacobiSym.legendreSym.to_jacobiSym, hv] at T
  rw [expEq, pow_mul, ← T];
  simpa only [Units.val_pow_eq_pow_val, Int.cast_pow] using
    congrArg (fun u : ℤˣ ↦ ((u.val : ℤ) : ZMod (q k i))) (signs k i v)

private lemma jac {k : ℕ} (P : ∀ i, (q k i).Prime) (a : ℤ) :
    jacobiSym a (N k) = ∏ i : J, jacobiSym a (q k i) := by
  change jacobiSym a (∏ i : J, q k i) = _; rw [Fin.prod_univ_four, Fin.prod_univ_four];
  have nz (i : J) : q k i ≠ 0 := (P i).ne_zero
  rw [jacobiSym.mul_right' a (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)) (nz 3),
    jacobiSym.mul_right' a (mul_ne_zero (nz 0) (nz 1)) (nz 2),
    jacobiSym.mul_right' a (nz 0) (nz 1)]

private lemma main (k : ℕ) (K : 0 < k) (P : ∀ i, (q k i).Prime) :
    (∀ a : U k,
        ∀ i : J,
          ((a.val.val : ℕ) : ZMod (q k i)) ^ ((N k - 1) / 2) =
            if chosen k i then ((jacobiSym (a.val.val : ℤ) (q k i)) : ZMod (q k i)) else 1) ∧
      (∀ v : V,
          16 * Nat.card { a : U k // ∀ i : J, jacobiSym (a.val.val : ℤ) (q k i) = v i } =
            (N k).totient) ∧
        (if k % 2 = 0 then 2 else 8) *
            Nat.card
              { a : U k //
                a.val ^ ((N k - 1) / 2) = (jacobiSym (a.val.val : ℤ) (N k) : ZMod (N k)) } =
          (N k).totient := by
  classical
  let pp (i : J) : Fact (q k i).Prime := ⟨P i⟩;
  let _ : NeZero (N k) := ⟨(Finset.prod_pos fun i _ ↦ (P i).pos).ne'⟩
  let e := ZMod.prodEquivPi (q k) (cop K P);
  let E := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  let ch (i : J) : (ZMod (q k i))ˣ →* ℤˣ :=
    Units.map (quadraticChar (ZMod (q k i))).toMonoidHom
  let s : U k →* V :=
    (MonoidHom.pi
          (fun i ↦ (ch i).comp (Pi.evalMonoidHom (fun i : J ↦ (ZMod (q k i))ˣ) i))).comp
      E.toMonoidHom
  have se : Function.Surjective s :=
    (Function.Surjective.piMap (fun i : J ↦ signature (qgt K i))).comp E.surjective
  have red (a : U k) (i : J) : e a.val i = ((a.val.val : ℕ) : ZMod (q k i)) := by
    nth_rw 1 [← ZMod.natCast_zmod_val a.val]; rw [map_natCast]; rfl
  have sig (a : U k) (i : J) : jacobiSym a.val.val (q k i) = ((s a i) : ℤ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym];
    change quadraticChar _ ((a.val.val : ℤ) : ZMod (q k i)) = quadraticChar _ (e a.val i);
    rw [red, Int.cast_natCast]
  have loc (a : U k) (i : J) := eval P i (a.val.val : ℤ) (s a i) (sig a i)
  refine ⟨?_, ?_, ?_⟩
  · intro a i; rw [sig]; simpa [apply_ite, Int.cast_natCast] using loc a i
  · intro v; let pred (w : V) := w = v
    have F := fiberCount s se pred;
    have tt : Nat.card { v' : V // pred v' } = 1 := Nat.card_unique
    have G := fiberCount s se (fun _ ↦ True);
    have ct : Nat.card V = 16 := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_units_int];
      decide
    have uu : Nat.card (U k) = (N k).totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have e' :
      { a : U k // ∀ i : J, jacobiSym (a.val.val : ℤ) (q k i) = v i } ≃
        { a : U k // pred (s a) } :=
      Equiv.subtypeEquivRight fun a ↦ by
        simp_rw [sig];
        exact
          ⟨fun h ↦ funext fun i ↦ Units.ext (h i), fun h i ↦
            congrArg Units.val (congrFun h i)⟩
    rw [Nat.card_congr e', F, tt, one_mul, ← uu]; simpa [ct] using G.symm
  · have char (a : U k) :
      a.val ^ ((N k - 1) / 2) = (jacobiSym (a.val.val : ℤ) (N k) : ZMod (N k)) ↔
        pat k (s a) := by
      rw [← e.injective.eq_iff, funext_iff]; apply forall_congr'; intro i;
      rw [map_pow, map_intCast, Pi.pow_apply, red, jac P]; simp_rw [sig];
      rw [← Units.coe_prod]; change _ = ((↑(∏ j, s a j) : ℤ) : ZMod (q k i)) ↔ _
      have Z := loc a i; rw [Int.cast_natCast] at Z; rw [Z]; let p := q k i;
      have : Fact (2 < p) := ⟨qgt K i⟩; generalize (if chosen k i then s a i else 1) = u;
      generalize (∏ j, s a j) = v;
      rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp [ZMod.neg_one_ne_one, Ne.symm]
    rw [Nat.card_congr (Equiv.subtypeEquivRight char), fiberCount s se, patternCard];
    have G := fiberCount s se (fun _ ↦ True);
    have ct : Nat.card V = 16 := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_units_int];
      decide
    have uu : Nat.card (U k) = (N k).totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rw [← uu]; have T : Nat.card (U k) = 16 * Nat.card s.ker := by simpa [ct] using G
    rw [T]; split_ifs <;> ring

end ChernickSigns

open ChernickSigns Finset

/-- **Half-power signatures of four-factor Chernick numbers.**

Let $k$ be positive. Suppose $6k+1$, $12k+1$, $18k+1$ and $36k+1$ are prime, and let
$N$ be their product. For a unit $a$ modulo $N$, write $s_1,s_2,s_3,s_4$ for its Legendre
signs at the four primes in that order. If $k$ is even, the half power $a^{(N-1)/2}$ is
one at every prime. If $k$ is odd, its four residues are $(1,s_2,1,s_4)$. Each of the
sixteen sign patterns occurs equally often. Exactly half the units for even $k$, and one
eighth for odd $k$, have half power equal to their Jacobi symbol modulo $N$.

Source: Keith Conrad, [Carmichael Numbers and Korselt’s Criterion](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/carmichaelkorselt.pdf#page=3),
Example 3 and the four-factor exercise on p. 3. The parity distinction, local powers and
exact counts follow from the prime-field quadratic characters and the Chinese remainder
theorem. -/
public theorem half_power_signatures_four_factor_chernick (k : ℕ) (K : 0 < k)
    (P :
      ∀ i : Fin 4, ((![6 * k + 1, 12 * k + 1, 18 * k + 1, 36 * k + 1] : Fin 4 → ℕ) i).Prime) :
    let factors : Fin 4 → ℕ := ![6 * k + 1, 12 * k + 1, 18 * k + 1, 36 * k + 1];
    let n := ∏ i : Fin 4, factors i
    (∀ a : (ZMod n)ˣ,
        ∀ i : Fin 4,
          ((a.val.val : ℕ) : ZMod (factors i)) ^ ((n - 1) / 2) =
            if k % 2 = 1 ∧ (i = 1 ∨ i = 3) then
              ((jacobiSym (a.val.val : ℤ) (factors i)) : ZMod (factors i))
            else 1) ∧
      (∀ v : Fin 4 → ℤˣ,
          16 *
              Nat.card
                { a : (ZMod n)ˣ //
                  ∀ i : Fin 4, jacobiSym (a.val.val : ℤ) (factors i) = v i } =
            n.totient) ∧
        (if k % 2 = 0 then 2 else 8) *
            Nat.card
              { a : (ZMod n)ˣ //
                a.val ^ ((n - 1) / 2) = (jacobiSym (a.val.val : ℤ) n : ZMod n) } =
          n.totient :=
  main k K P

/-- **The two parity cases at parameters one and fifty-six.**

For $N=63973$, exactly 5832 of the 46656 units have half power equal to their Jacobi
symbol. For $N=461574735553$, exactly 229419122688 of the 458838245376 units do. The
four prime factors in the second case are 337, 673, 1009 and 2017.

Source: Keith Conrad, [Carmichael Numbers and Korselt’s Criterion](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/carmichaelkorselt.pdf#page=3),
p. 3, gives the four-factor family under simultaneous primality. These two counts are
derived by substituting one odd and one even parameter. -/
public theorem euler_jacobi_counts_chernick_one_and_fifty_six :
    let c (n : ℕ) :=
      Nat.card { a : (ZMod n)ˣ // a.val ^ ((n - 1) / 2) = (jacobiSym a.val.val n : ZMod n) }
    c 63973 = 5832 ∧ c 461574735553 = 229419122688 := by
  dsimp only; have a := (main 1 (by decide) (by decide +kernel)).2.2;
  have b := (main 56 (by decide) (by decide +kernel)).2.2
  change 8 * _ = (N 1).totient at a; change 2 * _ = (N 56).totient at b
  have t (k : ℕ) (h : ∀ i, (q k i).Prime) (K : 0 < k) : (N k).totient = ∏ i, (q k i - 1) := by
    rw [N, Fin.prod_univ_four, Fin.prod_univ_four]; have C := cop K h
    rw [Nat.totient_mul
        (((C (by decide : (0 : J) ≠ 3)).mul_left (C (by decide : (1 : J) ≠ 3))).mul_left
          (C (by decide : (2 : J) ≠ 3))),
      Nat.totient_mul ((C (by decide : (0 : J) ≠ 2)).mul_left (C (by decide : (1 : J) ≠ 2))),
      Nat.totient_mul (C (by decide : (0 : J) ≠ 1))];
    simp_rw [Nat.totient_prime (h _)]
  rw [t _ (by decide +kernel) (by decide)] at a b
  change
    8 *
        Nat.card
          { x : (ZMod 63973)ˣ //
            x.val ^ ((63973 - 1) / 2) = (jacobiSym x.val.val 63973 : ZMod 63973) } =
      46656 at a
  change
    2 *
        Nat.card
          { x : (ZMod 461574735553)ˣ //
            x.val ^ ((461574735553 - 1) / 2) =
              (jacobiSym x.val.val 461574735553 : ZMod 461574735553) } =
      458838245376 at b;
  omega

end MetaMathlibExt
