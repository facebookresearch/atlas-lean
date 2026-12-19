/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Lifts of translations on a quintic Artin–Schreier curve
-/
namespace QuinticTranslationLifts
open Finset
private abbrev B :=
  ZMod 2

private abbrev Q :=
  QuadraticAlgebra B 1 1

private abbrev TranslationField :=
  QuadraticAlgebra (QuadraticAlgebra (ZMod 2) 1 1) QuadraticAlgebra.omega 1

private abbrev K :=
  TranslationField

private abbrev V :=
  Fin 16

private abbrev G :=
  V × V

private def qu (n : ℕ) : Q :=
  ⟨(n % 2 : ℕ), ((n / 2) % 2 : ℕ)⟩

private def dec (i : V) : K :=
  ⟨qu i.val, qu (i.val / 4)⟩

private def enc (k : K) : V :=
  ⟨(k.re.re.val + 2 * k.re.im.val + 4 * k.im.re.val + 8 * k.im.im.val) % 16, by omega⟩

private instance instQuinticBaseFintype : Fintype Q :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : B) 1).symm

private instance instQuinticExtensionFintype : Fintype K :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (QuadraticAlgebra.omega : Q) 1).symm

private def fieldEquiv : V ≃ K :=
  { toFun := dec, invFun := enc, left_inv := by decide +kernel,
    right_inv := by decide +kernel }

private def plus (a b : V) : V :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩

private def expTab : Fin 15 → V :=
  ![1, 4, 6, 14, 5, 2, 8, 11, 7, 10, 3, 12, 13, 9, 15]

private def logTab : V → ℕ :=
  ![0, 0, 5, 10, 1, 4, 2, 8, 6, 13, 9, 7, 11, 12, 3, 14]

private def mul (a b : V) : V :=
  if a = 0 ∨ b = 0 then 0 else expTab ⟨(logTab a + logTab b) % 15, by omega⟩

private def pow (a : V) (n : ℕ) : V :=
  if n = 0 then 1 else if a = 0 then 0 else expTab ⟨(n * logTab a) % 15, by omega⟩

private lemma ops :
    (∀ a b, dec (plus a b) = dec a + dec b) ∧
      (∀ a b, dec (mul a b) = dec a * dec b) ∧
        (∀ a : V, ∀ n : Fin 17, dec (pow a n.val) = dec a ^ n.val) :=
  by decide +kernel

private def lift (u : G) : Prop :=
  plus (pow u.2 2) u.2 = pow u.1 5

private instance instTranslationLiftDecidable (u : G) : Decidable (lift u) := by
  unfold lift; infer_instance

private def H : Finset G :=
  univ.filter lift

private def m (u w : G) : G :=
  (plus u.1 w.1,
    plus (plus u.2 w.2) (plus (mul (pow u.1 8) (pow w.1 2)) (mul (pow u.1 4) w.1)))

private def q (a : V) : V :=
  plus (pow a 10) (pow a 5)

private def pl (a b : V) : Finset V :=
  {0, a, b, plus a b}

private def rep : Fin 35 → V × V :=
  ![(1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 14), (2, 4), (2, 5), (2, 8),
    (2, 9), (2, 12), (2, 13), (3, 4), (3, 5), (3, 8), (3, 9), (3, 12), (3, 13), (4, 8),
    (4, 9), (4, 10), (4, 11), (5, 8), (5, 9), (5, 10), (5, 11), (6, 8), (6, 9), (6, 10),
    (6, 11), (7, 8), (7, 9), (7, 10), (7, 11)]

private def gens : Fin 35 → G × G :=
  ![((2, 6), (1, 2)), ((4, 4), (1, 2)), ((6, 6), (1, 2)), ((9, 4), (1, 2)),
    ((11, 4), (1, 2)), ((12, 6), (1, 2)), ((15, 6), (1, 2)), ((2, 6), (4, 4)),
    ((2, 6), (5, 4)), ((2, 6), (8, 2)), ((2, 6), (9, 4)), ((2, 6), (14, 2)),
    ((2, 6), (13, 2)), ((3, 4), (4, 4)), ((3, 4), (5, 4)), ((3, 4), (8, 2)),
    ((3, 4), (10, 2)), ((3, 4), (12, 6)), ((3, 4), (13, 2)), ((4, 4), (8, 2)),
    ((4, 4), (13, 2)), ((4, 4), (10, 2)), ((4, 4), (11, 4)), ((5, 4), (8, 2)),
    ((5, 4), (9, 4)), ((5, 4), (10, 2)), ((5, 4), (14, 2)), ((6, 6), (8, 2)),
    ((6, 6), (9, 4)), ((6, 6), (10, 2)), ((6, 6), (13, 2)), ((7, 6), (8, 2)),
    ((7, 6), (14, 2)), ((7, 6), (10, 2)), ((7, 6), (11, 4))]

private def typ (i : Fin 35) : ℕ :=
  ((pl (rep i).1 (rep i).2).filter fun x => q x = 1).card

private def image8 (i : Fin 35) (n : Fin 8) : G :=
  let (r, s) := gens i
  let a := ![((0, 0) : G), r, m r r, m (m r r) r] ⟨n.val % 4, by omega⟩
  if n.val < 4 then a else m a s

private def mod8 (t : ℕ) (x y : Fin 8) : Fin 8 :=
  let j := x.val / 4
  let l := y.val / 4
  let k := y.val % 4
  let z :=
    (x.val % 4 + (if j = 1 ∧ t ≠ 2 then 4 - k else k) +
          (if t = 3 then 2 * j * l else 0)) %
        4 +
      4 * ((j + l) % 2)
  ⟨z, by dsimp [z]; omega⟩

private def flag (i : Fin 35) : Finset G :=
  H.filter fun x => x.1 ∈ pl (rep i).1 (rep i).2

private lemma enumerate :
    (∀ u : G, lift u → m u u = (0, q u.1)) ∧
      (∀ x : V, q x = 0 ∨ q x = 1) ∧
        (∀ a : V, ((univ : Finset V).filter fun d => lift (a, d)).card = 2) ∧
          (∀ a b : V,
              a ≠ 0 → b ≠ 0 → a ≠ b → ∃ i : Fin 35, pl a b = pl (rep i).1 (rep i).2) ∧
            (∀ i j : Fin 35, pl (rep i).1 (rep i).2 = pl (rep j).1 (rep j).2 → i = j) :=
  by decide +kernel

private lemma counts :
    H.card = 32 ∧
      (H.filter fun u => u ≠ (0, 0) ∧ m u u = (0, 0)).card = 11 ∧
        (H.filter fun u => m u u ≠ (0, 0)).card = 20 ∧
          q 1 = 0 ∧
            ∀ t : Fin 3,
              ((univ : Finset (Fin 35)).filter fun i => typ i = t.val + 1).card =
                ![10, 15, 10] t :=
  by decide +kernel

private lemma model (i : Fin 35) :
    1 ≤ typ i ∧
      typ i ≤ 3 ∧
        (univ.image (image8 i)) = flag i ∧
          (∀ a b : Fin 8, image8 i a = image8 i b → a = b) ∧
            ∀ a b : Fin 8, image8 i (mod8 (typ i) a b) = m (image8 i a) (image8 i b) :=
  by fin_cases i <;> decide +kernel

private def val (u : G) : K × K :=
  (dec u.1, dec u.2)

private def composeTranslation (u w : TranslationField × TranslationField) :
    TranslationField × TranslationField :=
  (u.1 + w.1, u.2 + w.2 + u.1 ^ 8 * w.1 ^ 2 + u.1 ^ 4 * w.1)

private lemma comp (u w : G) : val (m u w) = composeTranslation (val u) (val w) := by
  have e (a : V) (n : ℕ) (hn : n < 17) : dec (pow a n) = dec a ^ n := ops.2.2 a ⟨n, hn⟩
  apply Prod.ext
  · exact ops.1 ..
  · dsimp [val, m, composeTranslation]
    simp only [ops.1, ops.2.1, e _ 8 (by decide), e _ 2 (by decide), e _ 4 (by decide)]
    ring

private lemma actual (a d : V) : lift (a, d) ↔ (dec d) ^ 2 + dec d = (dec a) ^ 5 := by
  change plus (pow d 2) d = pow a 5 ↔ _; rw [← fieldEquiv.injective.eq_iff]
  change dec _ = dec _ ↔ _
  rw [ops.1, show dec (pow d 2) = dec d ^ 2 from ops.2.2 d 2,
    show dec (pow a 5) = dec a ^ 5 from ops.2.2 a 5]

private def tr (u : K × K) (x y : K) : K × K :=
  (x + u.1, y + u.1 ^ 8 * x ^ 2 + u.1 ^ 4 * x + u.2)

private lemma action {R : Type*} [CommRing R] [CharP R 2] (f : K →+* R) (a d : K)
    (h : d ^ 2 + d = a ^ 5) (x y : R) :
    let A := f a
    let D := f d
    (y + A ^ 8 * x ^ 2 + A ^ 4 * x + D) ^ 2 + (y + A ^ 8 * x ^ 2 + A ^ 4 * x + D) -
        (x + A) ^ 5 =
      y ^ 2 + y - x ^ 5 := by
  intro A D
  have a16 : A ^ 16 = A := by
    have z : ∀ a : K, a ^ 16 = a := by decide +kernel
    simpa only [A, map_pow] using congrArg f (z a)
  have dz : D ^ 2 + D = A ^ 5 := by simpa only [A, D, map_pow, map_add] using congrArg f h
  have f4 : (x + A) ^ 4 = x ^ 4 + A ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, CharTwo.add_sq, CharTwo.add_sq, ← pow_mul, ←
      pow_mul]
  rw [show (x + A) ^ 5 = (x ^ 4 + A ^ 4) * (x + A) by rw [pow_succ, f4]]
  simp only [CharTwo.add_sq, mul_pow, ← pow_mul]
  linear_combination
    x ^ 4 * a16 + dz + (A ^ 8 * x ^ 2) * (CharTwo.two_eq_zero : (2 : R) = 0)

private def E : G ≃ K × K :=
  fieldEquiv.prodCongr fieldEquiv

private def L (u : K × K) : Prop :=
  u.2 ^ 2 + u.2 = u.1 ^ 5

private def P (i : Fin 35) : Finset K :=
  (pl (rep i).1 (rep i).2).map fieldEquiv.toEmbedding

private lemma liftE (u : G) : u ∈ H ↔ L (E u) := by
  rw [H, mem_filter]
  exact (and_iff_right (mem_univ _)).trans (actual ..)

private lemma liftComp (x y : G) : E (m x y) = composeTranslation (E x) (E y) :=
  comp ..

private lemma subset (a b : V) :
    (pl a b).map fieldEquiv.toEmbedding = {0, dec a, dec b, dec a + dec b} := by
  simp only [pl, map_insert, map_singleton]; rw [← ops.1]; rfl

private lemma sizes :
    Nat.card { u : K × K // L u } = 32 ∧
      Nat.card { u : K × K // L u ∧ u ≠ (0, 0) ∧ composeTranslation u u = (0, 0) } = 11 ∧
        Nat.card { u : K × K // L u ∧ composeTranslation u u ≠ (0, 0) } = 20 := by
  have ct {s : Finset G} {h : K × K → Prop} (iff : ∀ u, u ∈ s ↔ h (E u)) :
    Nat.card { x // h x } = s.card := by
    rw [← Nat.card_congr (Equiv.subtypeEquiv E iff), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have e : E (0, 0) = (0, 0) := by decide +kernel
  refine ⟨(ct liftE).trans counts.1, ?_, ?_⟩
  · trans (H.filter fun u => u ≠ (0, 0) ∧ m u u = (0, 0)).card
    · apply ct; intro u
      simp only [mem_filter, liftE, ← liftComp, ← e, ne_eq, E.injective.eq_iff]
    · exact counts.2.1
  · trans (H.filter fun u => m u u ≠ (0, 0)).card
    · apply ct; intro u
      simp only [mem_filter, liftE, ← liftComp, ← e, ne_eq, E.injective.eq_iff]
    · exact counts.2.2.1

private lemma classes (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    ∃! i : Fin 35, P i = {0, a, b, a + b} := by
  obtain ⟨x, rfl⟩ := fieldEquiv.surjective a; obtain ⟨y, rfl⟩ := fieldEquiv.surjective b
  have z : dec 0 = 0 := by decide +kernel
  obtain ⟨i, hi⟩ :=
    enumerate.2.2.2.1 x y (fun e => ha (e ▸ z)) (fun e => hb (e ▸ z))
      (fun e => hne (congrArg dec e))
  change ∃! i : Fin 35, P i = {0, dec x, dec y, dec x + dec y}; rw [← subset x y]
  refine ⟨i, congrArg (Finset.map fieldEquiv.toEmbedding) hi.symm, ?_⟩; intro j hj
  apply enumerate.2.2.2.2; apply Finset.map_injective fieldEquiv.toEmbedding
  exact hj.trans ((congrArg (Finset.map fieldEquiv.toEmbedding) hi))

private lemma eight (i : Fin 35) :
    ∃ e : Fin 8 ≃ { u : K × K // L u ∧ u.1 ∈ P i },
      ∀ x y,
        E (image8 i (mod8 (typ i) x y)) = (e (mod8 (typ i) x y)).val ∧
          (e (mod8 (typ i) x y)).val = composeTranslation (e x).val (e y).val := by
  have h := model i
  let t : Fin 8 → ↥(flag i) := fun x =>
    ⟨image8 i x, h.2.2.1 ▸ mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  let e0 :=
    Equiv.ofBijective t
      ⟨fun a b e => h.2.2.2.1 a b (congrArg Subtype.val e), by
        rintro ⟨y, hy⟩
        rw [← h.2.2.1] at hy; obtain ⟨x, _, hx⟩ := mem_image.mp hy
        exact ⟨x, Subtype.ext hx⟩⟩
  let e1 : ↥(flag i) ≃ { u : K × K // L u ∧ u.1 ∈ P i } :=
    Equiv.subtypeEquiv E
      (fun u => by
        rw [show u ∈ flag i ↔ u ∈ H ∧ u.1 ∈ pl (rep i).1 (rep i).2 from mem_filter,
          liftE]
        apply and_congr_right; intro _
        change _ ↔ fieldEquiv u.1 ∈ Finset.map fieldEquiv.toEmbedding _
        rw [mem_map_equiv]; simp)
  refine ⟨e0.trans e1, ?_⟩; intro x y; refine ⟨rfl, ?_⟩
  change E (image8 i (mod8 (typ i) x y)) = _; rw [h.2.2.2.2, liftComp]; rfl

private lemma squareOne : (1 : K) ^ 10 + (1 : K) ^ 5 = 0 := by decide +kernel

private lemma qDec (a : V) : dec (q a) = dec a ^ 10 + dec a ^ 5 :=
  (ops.1 _ _).trans
    (congrArg₂ (fun (l r : K) => l + r) (ops.2.2 a ⟨10, by decide⟩)
      (ops.2.2 a ⟨5, by decide⟩))

private lemma packedProduct (u w : G) :
    (dec (m u w).1, dec (m u w).2) =
      (dec u.1 + dec w.1,
        dec u.2 + dec w.2 + (dec u.1) ^ 8 * (dec w.1) ^ 2 + (dec u.1) ^ 4 * dec w.1) :=
  by have c := comp u w; dsimp only [composeTranslation, val] at c; exact c

private lemma mappedProduct (u w : G) (R : Type*) [CommRing R]
    (f : TranslationField →+* R) :
    (f (dec (m u w).1), f (dec (m u w).2)) =
      (f (dec u.1) + f (dec w.1),
        f (dec u.2) + f (dec w.2) + f (dec u.1) ^ 8 * f (dec w.1) ^ 2 +
          f (dec u.1) ^ 4 * f (dec w.1)) := by
  have eq :=
    congrArg (fun x : TranslationField × TranslationField => (f x.1, f x.2))
      (packedProduct u w)
  simpa only [map_add, map_mul, map_pow] using eq

private lemma packedLift (u : G) : u ∈ H ↔ (dec u.2) ^ 2 + dec u.2 = (dec u.1) ^ 5 := by
  exact liftE u

private lemma mappedSquare (a : V) (R : Type*) [CommRing R] (f : K →+* R) :
    f (dec (q a)) = f (dec a) ^ 10 + f (dec a) ^ 5 := by
  simpa only [map_add, map_pow] using congrArg f (qDec a)

private lemma decodeZero : dec 0 = (0 : TranslationField) := by decide +kernel

private lemma decodeOne : dec 1 = (1 : TranslationField) := by decide +kernel

/-- **Translation subgroups of the quintic Artin–Schreier curve over sixteen elements.**
On $y^2+y=x^5$ over $k=\mathbf F_{16}$, the $32$ lifts of translations are
$(x,y)\mapsto(x+a,y+a^8x^2+a^4x+d)$, where $a,d\in k$ and $d^2+d=a^5$.
For each $a$ there are two choices of $d$. Squaring adds $q(a)=a^{10}+a^5$ to $y$.
There are $11$ nonidentity involutions and $20$ elements of order four. In particular
$q(1)=0$, so an order-four lift cannot be assumed for every nonzero translation.

Each of the $35$ two-dimensional subspaces of the additive translation space has
an inverse image of order eight. Exactly $10$ are dihedral, $15$ are $C_4\times C_2$,
and $10$ are quaternion. These counts concern the inverse images of distinct planes,
not conjugacy classes or the full automorphism group. In each plane count the nonzero
vectors on which $q=1$. Counts $1,2,3$ distinguish the three group types in that order.
The multiplication laws are verified in normal form $r^i s^j$, $0\le i<4$ and
$0\le j<2$: $s$ inverts $r$ in the dihedral and quaternion cases and centralizes it
in the abelian case; $s^2=r^2$ only in the quaternion case, and $s^2=1$ otherwise.
Any two lifts above the same translation differ by the deck involution, since the
kernel of $y\mapsto y^2+y$ in a field of characteristic two is $\{0,1\}$.

Source: posed as an exercise in I. Bouw and S. Wewers, [Group actions on curves and the lifting problem](https://swc-math.github.io/aws/2012/2012BouwWewersNotesPreliminary.pdf#page=19),
Exercise 2.24(a)–(d), pp. 19–20. The curve and translation equation are from the
exercise. The square law and the quintic subgroup counts are derived here. -/
public theorem
  translation_subgroups_of_the_quintic_artin_schreier_curve_over_sixteen_elements :
    let K := QuadraticAlgebra (QuadraticAlgebra (ZMod 2) 1 1) QuadraticAlgebra.omega 1
    let N (t : ℕ) (x y : Fin 8) : Fin 8 :=
      let j := x.val / 4
      let l := y.val / 4
      let k := y.val % 4
      ⟨(x.val % 4 + (if j = 1 ∧ t ≠ 2 then 4 - k else k) +
              (if t = 3 then 2 * j * l else 0)) %
            4 +
          4 * ((j + l) % 2),
        by omega⟩
    (∀ (R : Type) [CommRing R] [CharP R 2] (f : K →+* R) (a d : K),
        d ^ 2 + d = a ^ 5 →
          ∀ x y : R,
            let A := f a
            let D := f d
            (y + A ^ 8 * x ^ 2 + A ^ 4 * x + D) ^ 2 +
                  (y + A ^ 8 * x ^ 2 + A ^ 4 * x + D) -
                (x + A) ^ 5 =
              y ^ 2 + y - x ^ 5) ∧
      Nat.card { u : K × K // u.2 ^ 2 + u.2 = u.1 ^ 5 } = 32 ∧
        ∃ ν : (Fin 16) → K,
          ∃ H : Finset (Fin 16 × Fin 16),
            ∃ m : (Fin 16 × Fin 16) → (Fin 16 × Fin 16) → (Fin 16 × Fin 16),
              ∃ q : (Fin 16) → (Fin 16),
                ∃ add : (Fin 16) → (Fin 16) → (Fin 16),
                  ∃ planes : Fin 35 → Finset (Fin 16),
                    ∃ kind : Fin 35 → ℕ,
                      Function.Bijective ν ∧
                        (∀ u : (Fin 16 × Fin 16),
                            u ∈ H ↔ (ν u.2) ^ 2 + ν u.2 = (ν u.1) ^ 5) ∧
                          (∀ u w : (Fin 16 × Fin 16),
                              ∀ (R : Type) [CommRing R] (f : K →+* R),
                                (f (ν (m u w).1), f (ν (m u w).2)) =
                                  (f (ν u.1) + f (ν w.1),
                                    f (ν u.2) + f (ν w.2) +
                                        f (ν u.1) ^ 8 * f (ν w.1) ^ 2 +
                                      f (ν u.1) ^ 4 * f (ν w.1))) ∧
                            (∀ a b, ν (add a b) = ν a + ν b) ∧
                              (∀ a (R : Type) [CommRing R] (f : K →+* R),
                                  f (ν (q a)) = f (ν a) ^ 10 + f (ν a) ^ 5) ∧
                                ν 0 = 0 ∧
                                  ν 1 = 1 ∧
                                    q 1 = 0 ∧
                                      (∀ a : (Fin 16),
                                          ((univ : Finset (Fin 16)).filter fun d =>
                                                (a, d) ∈ H).card =
                                            2) ∧
                                        (∀ u ∈ H, m u u = (0, q u.1)) ∧
                                          (H.filter fun u =>
                                                  u ≠ (0, 0) ∧ m u u = (0, 0)).card =
                                              11 ∧
                                            (H.filter fun u => m u u ≠ (0, 0)).card = 20 ∧
                                              (∀ a b : (Fin 16),
                                                  a ≠ 0 →
                                                    b ≠ 0 →
                                                      a ≠ b →
                                                        ∃! i : Fin 35,
                                                          planes i = {0, a, b, add a b}) ∧
                                                (∀ i : Fin 35,
                                                    (planes i).card = 4 ∧
                                                      kind i =
                                                          ((planes i).filter fun a =>
                                                              q a = 1).card ∧
                                                        1 ≤ kind i ∧
                                                          kind i ≤ 3 ∧
                                                            ∃ e :
                                                              Fin 8 ≃
                                                                ↥(H.filter fun u =>
                                                                    u.1 ∈ planes i),
                                                              ∀ x y,
                                                                (e (N (kind i) x y)).val =
                                                                  m (e x).val (e y).val) ∧
                                                  ∀ j : Fin 3,
                                                    ((univ : Finset (Fin 35)).filter
                                                          fun i =>
                                                          kind i = j.val + 1).card =
                                                      ![10, 15, 10] j := by
  intro K N
  refine ⟨fun R _ _ => @action R _ _, sizes.1, ?_⟩
  refine ⟨dec, H, m, q, plus, fun i => pl (rep i).1 (rep i).2, typ, ?_⟩
  refine
    ⟨fieldEquiv.bijective, packedLift, ?_, ops.1, ?_, decodeZero, decodeOne,
      counts.2.2.2.1, ?_, ?_, counts.2.1, counts.2.2.1, ?_, ?_, counts.2.2.2.2⟩
  · intro u w R _ f; exact mappedProduct u w R f
  · intro a R _ f; exact mappedSquare a R f
  · intro a
    trans ((univ : Finset QuinticTranslationLifts.V).filter fun d => lift (a, d)).card
    · apply congrArg Finset.card; apply filter_congr; intro d _
      exact (mem_filter.trans (and_iff_right (mem_univ _)))
    · exact enumerate.2.2.1 a
  · intro u hu; exact enumerate.1 u (mem_filter.mp hu).2
  · intro a b ha hb hn; obtain ⟨i, hi⟩ := enumerate.2.2.2.1 a b ha hb hn
    refine ⟨i, hi.symm, ?_⟩; intro j hj; exact enumerate.2.2.2.2 _ _ (hj.trans hi)
  · intro i; have h := model i
    refine
      ⟨(by decide +kernel : ∀ i : Fin 35, (pl (rep i).1 (rep i).2).card = 4) i, rfl, h.1,
        h.2.1, ?_⟩
    let t : Fin 8 → ↥(flag i) := fun x =>
      ⟨image8 i x, h.2.2.1 ▸ mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
    let e :=
      Equiv.ofBijective t
        ⟨fun a b eq => h.2.2.2.1 a b (congrArg Subtype.val eq), by
          rintro ⟨y, hy⟩
          rw [← h.2.2.1] at hy; obtain ⟨x, _, hx⟩ := mem_image.mp hy
          exact ⟨x, Subtype.ext hx⟩⟩
    exact ⟨e, h.2.2.2.2⟩


end QuinticTranslationLifts
