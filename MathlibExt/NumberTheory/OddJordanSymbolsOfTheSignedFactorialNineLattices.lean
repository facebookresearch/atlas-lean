/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Odd Jordan symbols of the sign variants of a rank-nine diagonal lattice
-/

namespace SignedFactorialNine
open Finset
private abbrev V :=
  Fin 9 → ℤ

private def diag (a : Fin 512) (i : Fin 9) : ℤ :=
  if a.val.testBit i.val then (i.val + 1 : ℕ) else -(i.val + 1 : ℕ)

private def L : Finset (Fin 512) :=
  univ.filter fun a =>
    ((univ : Finset (Fin 9)).filter fun i => a.val.testBit i.val).card = 4

private def leg (p : ℕ) (a : ℤ) : ℤ :=
  if a ^ (p / 2) % (p : ℤ) = 1 then 1 else -1

private def level (p i : ℕ) : ℕ :=
  if p ^ 2 ∣ i + 1 then 2 else if p ∣ i + 1 then 1 else 0

private def block (p j : ℕ) : Finset (Fin 9) :=
  univ.filter fun i => level p i.val = j

private def det (p j : ℕ) (a : Fin 512) : ℤ :=
  ∏ i ∈ block p j, diag a i / (p : ℤ) ^ j

private def sig (p : ℕ) (a : Fin 512) : ℤ :=
  (∑ j ∈ range 3,
      (((block p j).card : ℤ) * (p : ℤ) ^ j +
        (if j % 2 = 1 ∧ leg p (det p j a) = -1 then 4 else 0))) %
    8

private def rat (a : Fin 512) : ℤ × ℤ × ℤ :=
  (sig 3 a, sig 5 a, sig 7 a)

private def loc (a : Fin 512) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (leg 3 (det 3 0 a), leg 3 (det 3 1 a), leg 3 (det 3 2 a), leg 5 (det 5 0 a),
    leg 5 (det 5 1 a), leg 7 (det 7 0 a), leg 7 (det 7 1 a))

private def family (f : Fin 512 → ℤ × ℤ × ℤ) (a : Fin 512) : ℕ :=
  (L.filter fun b => f b = f a).card

private def ref : Fin 512 :=
  170

private lemma determinants : ∀ a ∈ L, ∏ i, diag a i = -362880 := by decide +kernel

private lemma exterior {p : ℕ} (hp : 9 < p) (a : Fin 512) (ha : a ∈ L) :
    block p 0 = univ ∧
      block p 1 = ∅ ∧ block p 2 = ∅ ∧ det p 0 a = -362880 ∧ sig p a = 1 := by
  have l (i : Fin 9) : level p i.val = 0 := by
    have b := i.isLt
    have x : ¬p ∣ i.val + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have y : ¬p ^ 2 ∣ i.val + 1 := fun z =>
      x (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) z)
    simp [level, x, y]
  have z0 : block p 0 = univ := by ext i; simp [block, l]
  have z1 : block p 1 = ∅ := by ext i; simp [block, l]
  have z2 : block p 2 = ∅ := by ext i; simp [block, l]
  refine ⟨z0, z1, z2, ?_, ?_⟩
  · simpa only [det, z0, pow_zero, Int.ediv_one] using determinants a ha
  · simp [sig, Finset.sum_range_succ, z0, z1, z2, det, leg,
      Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) (show (1 : ℤ) < p from by omega)]

private lemma faith : Function.Injective diag := by
  intro a b e
  have bit (i : Fin 9) : a.val.testBit i.val = b.val.testBit i.val := by
    have z := congrFun e i; dsimp [diag] at z; split_ifs at z <;> simp_all <;> omega
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j; by_cases h : j < 9
  · exact bit ⟨j, h⟩
  · have two : 512 ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ j by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt two),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt two)]

private def coeff (a : Fin 512) (x : V) : ℤ :=
  ∑ i, diag a i * x i ^ 2

private lemma forms : Function.Injective coeff := by
  intro a b e; apply faith; funext i
  have z := congrFun e (Pi.single (M := fun _ : Fin 9 => ℤ) i 1)
  simpa [coeff, Pi.single_apply] using z

private def fiber {T : Type*} [DecidableEq T] (f : Fin 512 → T) (t : T) : ℕ :=
  (L.filter fun b => f b = t).card

private def multiplicity {T : Type*} [DecidableEq T] (f : Fin 512 → T) (n : ℕ) : ℕ :=
  ((L.image f).filter fun t => fiber f t = n).card

private lemma dimensions :
    ∀ i : Fin 3,
      (block 3 i.val).card = ![6, 2, 1] i ∧
        (block 5 i.val).card = ![8, 1, 0] i ∧ (block 7 i.val).card = ![8, 1, 0] i :=
  by decide +kernel

private lemma signatures :
    rat ref = (5, 5, 3) ∧
      loc ref = (1, 1, -1, 1, 1, -1, -1) ∧ rat 263 = rat ref ∧ loc 263 ≠ loc ref :=
  by decide +kernel

private lemma rational (i : Fin 512) :
    fiber rat (rat i) = (L.filter fun a => rat a = rat i).card :=
  rfl

private abbrev RatSym :=
  ℤ × ℤ × ℤ

private abbrev IntSym :=
  ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def rkeys : Fin 4 → RatSym :=
  ![(1, 5, 7), (1, 5, 3), (5, 5, 7), (5, 5, 3)]

private def lkeys : Fin 8 → IntSym :=
  ![(-1, 1, 1, 1, 1, 1, 1), (1, -1, 1, 1, 1, 1, 1), (-1, -1, -1, 1, 1, -1, -1),
    (-1, -1, -1, 1, 1, 1, 1), (1, -1, 1, 1, 1, -1, -1), (-1, 1, 1, 1, 1, -1, -1),
    (1, 1, -1, 1, 1, -1, -1), (1, 1, -1, 1, 1, 1, 1)]

private def lookup (k n : ℕ) (a : Fin 512) : Fin (2 ^ k) :=
  ⟨(n >>> (k * a.val)) % (2 ^ k), Nat.mod_lt _ (pow_pos (by decide) _)⟩

private abbrev ri :=
  lookup 2
    (([2509761411951111633255891309977372044563740276817920,
      6234761502968691075043270754811712487804698659890344,
      3316310847817854383497452732814999368617599780114022,
      2012606551917431487303090040202054435412501579670386,
      7999786100734790216278959938006537404764485935487488,
      194906280227999984311935647175] : List ℕ).foldr (fun d a => d + 10 ^ 52 * a) 0)

private abbrev li :=
  lookup 3
    (([6890232997251192346467715659003937896550536782544896,
      4887500115706798568405464403421844358734755731142159,
      6519292930543135861128020097502126658305433893979517,
      633117961310117831105489697697958816090315190822756,
      9653790224295739784629280898467325576704284789030864,
      6139995435644386554556299749048482210173484659485120,
      3819154583369704031323037089501292445569601993033338,
      8215371862454870790485576629271868252815299089233830,
      1080] : List ℕ).foldr (fun d a => d + 10 ^ 52 * a) 0)

private lemma codes :
    (∀ a ∈ L, rat a = rkeys (ri a) ∧ loc a = lkeys (li a)) ∧
      Function.Injective rkeys ∧ Function.Injective lkeys := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro x y; exact (by decide +kernel : ∀ x y : Fin 4, rkeys x = rkeys y → x = y) x y
  · intro x y; fin_cases x <;> fin_cases y <;> decide +kernel

private lemma rc :
    L.card = 126 ∧
      L.image ri = univ ∧
        L.image li = univ ∧
          (∀ i : Fin 4, fiber ri i = ![26, 30, 30, 40] i) ∧
            (∀ i : Fin 8, fiber li i = ![10, 11, 15, 15, 15, 20, 20, 20] i) ∧
              fiber ri (ri ref) = 40 ∧
                fiber li (li ref) = 20 ∧ ref ∈ L ∧ (263 : Fin 512) ∈ L :=
  by decide +kernel

private lemma relate {S T : Type*} [DecidableEq S] [DecidableEq T] [Fintype S]
    (id : Fin 512 → S) (key : S → T) (f : Fin 512 → T) (inj : Function.Injective key)
    (v : ∀ a ∈ L, f a = key (id a)) (onto : L.image id = univ) :
    (L.image f).card = Fintype.card S ∧
      (∀ i : S, fiber f (key i) = fiber id i) ∧
        (∀ a ∈ L, ∀ b ∈ L, f a = f b ↔ id a = id b) := by
  have eq : L.image f = (L.image id).image key := by
    rw [image_image]; apply image_congr
    intro a h; exact v a h
  refine ⟨by rw [eq, card_image_of_injective _ inj, onto, card_univ], ?_, ?_⟩
  · intro i; unfold fiber; apply congrArg Finset.card; apply filter_congr; intro a ha
    rw [v a ha, inj.eq_iff]
  · intro a ha b hb; rw [v a ha, v b hb, inj.eq_iff]

/-- **Odd Jordan symbols in a signed diagonal family.**
Give $Q(x)=\sum_{i=1}^9\epsilon_i i x_i^2$ four positive and five negative
coefficients. All $126$ choices have determinant $-9!$. The rational
isometry classes have sizes $26,30,30,40$. Integral equivalence at every
odd prime gives eight types of sizes $10,11,15,15,15,20,20,20$; these
are not asserted to be full integral genera.

Use Conway's rational criterion at fixed determinant and real signature.
At an odd prime $p$, for each scale $p^j$ let $d_j$ be its dimension and
$u_j$ the product of its coefficients after division by $p^j$. The rational
signature is $\sum_j d_j p^j+4\sum_{j\text{ odd}}[({u_j}/p)=-1]\pmod8$.
Use the odd-prime integral criterion: the dimensions and determinant signs
of the constituents are complete. At primes $p>9$ only the unit scale
occurs. At $3,5,7$ the dimensions are $(6,2,1),(8,1),(8,1)$.

For $(-1,2,-3,4,-5,6,-7,8,-9)$ the rational signatures at $3,5,7$ are
$(5,5,3)$, and $40$ forms share them. The determinant signs at the
successive scales are $(+,+,-),(+,+),(-,-)$. Only $20$ forms share all
these signs. For instance $(1,2,3,-4,-5,-6,-7,-8,9)$ is rationally
isometric to the first form but not integrally isometric at every odd prime.

Source: J. Conway, [The genus of a quadratic form](https://swc-math.github.io/aws/2009/09ConwayNotesPrelim.pdf#page=7),
pp. 2–3 and 7–8. The criteria and alternating-sign example are from the
notes. The census of sign choices is derived here. -/
public theorem odd_jordan_symbols_of_the_signed_factorial_nine_lattices :
    let _instSignedLongKey : DecidableEq (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := Classical.decEq _
    let d (a : Fin 512) (i : Fin 9) : ℤ :=
      if a.val.testBit i.val then (i.val + 1 : ℕ) else -(i.val + 1 : ℕ)
    let Q (a : Fin 512) (x : Fin 9 → ℤ) : ℤ := ∑ i, d a i * x i ^ 2
    let T :=
      (univ : Finset (Fin 512)).filter fun a =>
        ((univ : Finset (Fin 9)).filter fun i => a.val.testBit i.val).card = 4
    let ch (p : ℕ) (v : ℤ) : ℤ := if v ^ (p / 2) % (p : ℤ) = 1 then 1 else -1
    let lev (p : ℕ) (i : Fin 9) : ℕ :=
      if p ^ 2 ∣ i.val + 1 then 2 else if p ∣ i.val + 1 then 1 else 0
    let B (p j : ℕ) := (univ : Finset (Fin 9)).filter fun i => lev p i = j
    let D (p j : ℕ) (a : Fin 512) : ℤ := ∏ i ∈ B p j, d a i / (p : ℤ) ^ j
    let sig (p : ℕ) (a : Fin 512) : ℤ :=
      (∑ j ∈ range 3,
          (((B p j).card : ℤ) * (p : ℤ) ^ j +
            (if j % 2 = 1 ∧ ch p (D p j a) = -1 then 4 else 0))) %
        8
    let r (a : Fin 512) := (sig 3 a, sig 5 a, sig 7 a)
    let l (a : Fin 512) :=
      (ch 3 (D 3 0 a), ch 3 (D 3 1 a), ch 3 (D 3 2 a), ch 5 (D 5 0 a), ch 5 (D 5 1 a),
        ch 7 (D 7 0 a), ch 7 (D 7 1 a))
    T.card = 126 ∧
      Function.Injective Q ∧
        (∀ a ∈ T, ∏ i, d a i = -362880) ∧
          (∀ p : ℕ, 9 < p → ∀ a ∈ T, D p 0 a = -362880 ∧ sig p a = 1) ∧
            (∀ i : Fin 3,
                (B 3 i.val).card = ![6, 2, 1] i ∧
                  (B 5 i.val).card = ![8, 1, 0] i ∧ (B 7 i.val).card = ![8, 1, 0] i) ∧
              (T.image r).card = 4 ∧
                (T.image l).card = 8 ∧
                  (∃ f : Fin 4 → ℤ × ℤ × ℤ,
                      Function.Injective f ∧
                        ∀ i, (T.filter fun a => r a = f i).card = ![26, 30, 30, 40] i) ∧
                    (∃ f : Fin 8 → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ,
                        Function.Injective f ∧
                          ∀ i,
                            (T.filter fun a => l a = f i).card =
                              ![10, 11, 15, 15, 15, 20, 20, 20] i) ∧
                      r 170 = (5, 5, 3) ∧
                        l 170 = (1, 1, -1, 1, 1, -1, -1) ∧
                          (T.filter fun a => r a = r 170).card = 40 ∧
                            (T.filter fun a => l a = l 170).card = 20 ∧
                              r 263 = r 170 ∧ l 263 ≠ l 170 := by
  intro _instSignedLongKey d Q T ch lev B D sig r l
  obtain ⟨a, b, c, e, f, g, h, j, _⟩ := rc; obtain ⟨v, u, z⟩ := codes
  obtain ⟨qr, fr, _⟩ := relate ri rkeys rat u (fun a ha => (v a ha).1) b
  obtain ⟨ql, fl, _⟩ := relate li lkeys loc z (fun a ha => (v a ha).2) c
  refine
    ⟨a, forms, determinants, fun _ hp a ha => (exterior hp a ha).2.2.2, dimensions, qr,
      ql, ⟨rkeys, u, fun i => (fr i).trans (e i)⟩,
      ⟨lkeys, z, fun i => (fl i).trans (f i)⟩, signatures.1, signatures.2.1, ?_, ?_,
      signatures.2.2⟩
  · change fiber rat (rat ref) = 40; rw [(v ref j).1, fr]; exact g
  · change fiber loc (loc ref) = 20; rw [(v ref j).2, fl]; exact h


end SignedFactorialNine
