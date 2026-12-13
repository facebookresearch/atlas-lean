/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Eight-torsion generators and cyclic subgroups over eighty-one elements
-/
namespace SupersingularDivisionOrbits
open Finset
private abbrev B :=
  ZMod 3

private abbrev Q :=
  QuadraticAlgebra B 2 0

private abbrev K :=
  QuadraticAlgebra Q (1 + QuadraticAlgebra.omega) 0

private abbrev F :=
  Fin 81

private abbrev V :=
  Fin 64

private def quad (n : ℕ) : Q :=
  ⟨(n % 3 : ℕ), ((n / 3) % 3 : ℕ)⟩

private def decode (i : F) : K :=
  ⟨quad i.val, quad (i.val / 9)⟩

private def encode (x : K) : F :=
  ⟨(x.re.re.val + 3 * x.re.im.val + 9 * x.im.re.val + 27 * x.im.im.val) % 81, by omega⟩

private lemma de (x : K) : decode (encode x) = x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  exact
    (by decide +kernel :
        ∀ a b c d : B, decode (encode ⟨⟨a, b⟩, ⟨c, d⟩⟩) = ⟨⟨a, b⟩, ⟨c, d⟩⟩)
      a b c d

private def trBits (i : Fin 3) : ℕ :=
  ![0xc98b04c952234486549911e34576e9c9a326070d1808080,
      0xe1bb6a13e74487084070c5cb1516284a03e797ae5ab15aa,
      0x4480f0a1019426494a84e74e1b6ad19c180fdf3d793664b]
    i

private def tr (i : F) : F :=
  let n : ℕ := i.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (trBits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def untrBits (i : Fin 3) : ℕ :=
  ![0x2038652a13ca932284f9c142034c9522c56aa6cc9608080,
      0x10603f3464c203e78e9c371e3452e58a9426491a243121c2,
      0xc98b070ddb11203c70d18bd72d7cf5e3b74e458a12d5a33]
    i

private def untr (i : F) : F :=
  let n : ℕ := i.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (untrBits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def expBits (i : Fin 3) : ℕ :=
  ![0x40f0a3e9a24b32845bb90604375cad38d40fca873624181,
      0x10ec19b38d3d5a3c2b6241813895427b322e97c798d6330,
      0xe2550a611647018ac86ca2977851f4968a8739268920c]
    i

private def exp (n : ℕ) : F :=
  let n : ℕ := n % 80
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (expBits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def logBits (i : Fin 3) : ℕ :=
  ![0xc098e85282c072a911a5aec436226010d08a563502a0000,
      0x75ea3891cda016ba30a79326892d39bc9704839732d2783,
      0x952316478a267c3cf9c86562cb672033f5f04821749c62b]
    i

private def log (x : F) : ℕ :=
  let n : ℕ := x.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (logBits h >>> (7 * (n % 27))) % 128
  t

private def dec (i : F) : K :=
  decode (tr i)

private def enc (x : K) : F :=
  untr (encode x)

private lemma inverse : Function.LeftInverse enc dec ∧ Function.RightInverse enc dec := by
  refine ⟨by decide +kernel, ?_⟩; intro x; unfold dec enc
  rw [(by decide +kernel : ∀ i : F, tr (untr i) = i), de]

private def mul (x y : F) : F :=
  if x = 0 ∨ y = 0 then 0 else exp (log x + log y)

private def plus1Bits (i : Fin 3) : ℕ :=
  ![0x44f8b409214c34884b992643385eb140e3d00b083828202,
      0x14dbf973cc3e5c401b7261c036913a8341eed6c59ace3b1,
      0xea6529e197430592a88c23157a49e4a6aac63a288d28d]
    i

private def plus1 (n : ℕ) : F :=
  let n : ℕ := n % 80
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (plus1Bits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def add (x y : F) : F :=
  if x = 0 then y else if y = 0 then x else mul x (plus1 (log y + 80 - log x))

private def neg (x : F) : F :=
  mul 2 x

private def sub (x y : F) : F :=
  add x (neg y)

private def power (x : F) (n : ℕ) : F :=
  if n = 0 then 1 else if x = 0 then 0 else exp (log x * n)

private def divide (x y : F) : F :=
  mul x (power y 79)

private lemma logs :
    (∀ i : Fin 80, exp i.val ≠ 0 ∧ log (exp i.val) = i.val) ∧
      (∀ x : F, log x < 80) ∧ (∀ x : F, x ≠ 0 → exp (log x) = x) :=
  by refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma quotientExp (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    mul x (exp (log y + 80 - log x)) = y := by
  let k := log y + 80 - log x; let i : Fin 80 := ⟨k % 80, by omega⟩
  have ee : exp i.val = exp k := by simp only [i, exp, Nat.mod_mod]
  have h := logs.1 i; rw [ee] at h; change mul x (exp k) = y; unfold mul
  simp only [hx, h.1, or_self, ↓reduceIte, h.2]; have vx := logs.2.1 x
  have vy := logs.2.1 y; have z : (log x + i.val) % 80 = log y := by dsimp [i, k]; omega
  calc
    exp (log x + i.val) = exp ((log x + i.val) % 80) := by simp only [exp, Nat.mod_mod]
    _ = y := by rw [z, logs.2.2 y hy]

private lemma exponents :
    (∀ i : Fin 80, dec (exp (i.val + 1)) = dec (exp i.val) * dec 3) ∧
      (∀ i : Fin 80, dec (plus1 i.val) = 1 + dec (exp i.val)) ∧
        (∀ x : F, x ≠ 0 → exp (log x) = x) ∧
          (∀ x y : F, x ≠ 0 → y ≠ 0 → mul x (exp (log y + 80 - log x)) = y) ∧
            dec (exp 0) = 1 ∧
              dec 0 = 0 ∧ dec 1 = 1 ∧ dec 2 = -1 ∧ (dec 3) ^ 4 + dec 3 + 2 = 0 := by
  exact
    ⟨by decide +kernel, by decide +kernel, logs.2.2, quotientExp, by decide +kernel, by
      decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma exp_mod (n : ℕ) : exp (n % 80) = exp n := by simp only [exp, Nat.mod_mod]

private lemma exp_add_one (n : ℕ) : exp (n % 80 + 1) = exp (n + 1) := by
  simp only [exp, Nat.mod_add_mod]

private lemma expE (n : ℕ) : dec (exp n) = (dec 3) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact exponents.2.2.2.2.1
  | succ n ih =>
    let i : Fin 80 := ⟨n % 80, by omega⟩; have h := exponents.1 i
    change dec (exp (n % 80 + 1)) = dec (exp (n % 80)) * dec 3 at h
    rw [exp_add_one, exp_mod, ih] at h; exact h

private lemma dm (x y : F) : dec (mul x y) = dec x * dec y := by
  by_cases h : x = 0 ∨ y = 0
  · rcases h with h | h <;> subst_vars <;> simp [mul, exponents.2.2.2.2.2.1]
  · have hx := fun (h0 : x = 0) => h (Or.inl h0)
    have hy := fun (h0 : y = 0) => h (Or.inr h0)
    have dx : dec x = (dec 3) ^ (log x) :=
      (congrArg dec (exponents.2.2.1 x hx)).symm.trans (expE _)
    have dy : dec y = (dec 3) ^ (log y) :=
      (congrArg dec (exponents.2.2.1 y hy)).symm.trans (expE _)
    simp only [mul, h, ↓reduceIte, expE, pow_add, dx, dy]

private lemma da (x y : F) : dec (add x y) = dec x + dec y := by
  by_cases hx : x = 0
  · subst x; simp [add, exponents.2.2.2.2.2.1]
  by_cases hy : y = 0
  · subst y; simp [add, hx, exponents.2.2.2.2.2.1]
  let n := log y + 80 - log x; have e := exponents.2.1 (⟨n % 80, by omega⟩ : Fin 80)
  change dec (plus1 (n % 80)) = 1 + dec (exp (n % 80)) at e; rw [exp_mod] at e
  have ee : plus1 (n % 80) = plus1 n := by simp only [plus1, Nat.mod_mod]
  rw [ee] at e
  change dec (if x = 0 then y else if y = 0 then x else mul x (plus1 n)) = _
  simp only [hx, hy, ↓reduceIte, dm, e, mul_add, mul_one]
  rw [← dm, exponents.2.2.2.1 x y hx hy]

private lemma fieldOps :
    (∀ x y : F, dec (add x y) = dec x + dec y ∧ dec (mul x y) = dec x * dec y) ∧
      (∀ x : F, x ≠ 0 → mul x (power x 79) = 1) ∧
        dec 0 = 0 ∧ dec 1 = 1 ∧ dec 2 = -1 ∧ (dec 3) ^ 4 + dec 3 + 2 = 0 :=
  ⟨fun x y => ⟨da x y, dm x y⟩, by decide +kernel, exponents.2.2.2.2.2⟩

private lemma units (a : K) (h : a ≠ 0) : IsUnit a := by
  obtain ⟨x, rfl⟩ := inverse.2.surjective a
  have hx : x ≠ 0 := fun z => h (z ▸ fieldOps.2.2.1); apply isUnit_iff_exists_inv.mpr
  refine ⟨dec (power x 79), ?_⟩
  rw [← (fieldOps.1 ..).2, fieldOps.2.1 x hx, fieldOps.2.2.2.1]

private lemma negE (x : F) : dec (neg x) = -dec x := by
  unfold neg
  rw [(fieldOps.1 ..).2, fieldOps.2.2.2.2.1, neg_one_mul]

private lemma subE (x y : F) : dec (sub x y) = dec x - dec y := by
  unfold sub
  rw [(fieldOps.1 ..).1, negE, sub_eq_add_neg]

private lemma pwE :
    ∀ x : F,
      dec (power x 2) = (dec x) ^ 2 ∧
        dec (power x 3) = (dec x) ^ 3 ∧ dec (power x 9) = (dec x) ^ 9 :=
  by decide +kernel

private def plus (i j : V) : V :=
  ⟨(i.val % 8 + j.val % 8) % 8 + 8 * ((i.val / 8 + j.val / 8) % 8), by omega⟩

private def sm (k : ℕ) (i : V) : V :=
  ⟨(k * (i.val % 8)) % 8 + 8 * ((k * (i.val / 8)) % 8), by omega⟩

private def cxBits (i : Fin 3) : ℕ :=
  ![0x1a7a810a982ca12cdcd3b3a3360e7028407313814f30180,
      0x14163054226cf0ca62b262dd44756e0038571c13762ca2a9, 0x29c0eda34e3a10dcb]
    i

private def cx (i : V) : F :=
  let n : ℕ := i.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (cxBits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def cyBits (i : Fin 3) : ℕ :=
  ![0x10da066ab1b2c88ae2cd6110fa06ac27279cac1800d35380,
      0xd261b990d5c46a19f1b36f419f588003d98f80206cd8f83, 0x13c586f5f348b3984d]
    i

private def cy (i : V) : F :=
  let n : ℕ := i.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (cyBits h >>> (7 * (n % 27))) % 128
  ⟨t % 81, by omega⟩

private def lap (i j : V) : F :=
  if cx i = cx j then divide 2 (mul 2 (cy i))
  else divide (sub (cy j) (cy i)) (sub (cx j) (cx i))

private def chord (i j : V) : Prop :=
  let k := plus i j
  if i = 0 then k = j
  else
    if j = 0 then k = i
    else
      if cx i = cx j ∧ cy i = neg (cy j) then k = 0
      else
        let l := lap i j
        k ≠ 0 ∧
          (if cx i = cx j then mul l (mul 2 (cy i)) = 2
            else mul l (sub (cx j) (cx i)) = sub (cy j) (cy i)) ∧
            cx k = sub (sub (power l 2) (cx i)) (cx j) ∧
              cy k = sub (mul l (sub (cx i) (cx k))) (cy i)

private instance instTernaryDivisionChordDec (i j : V) : Decidable (chord i j) := by
  unfold chord; infer_instance

private def chordRow (i : V) : Prop :=
  ∀ j : V, chord i j

private instance instDivisionChordRow (i : V) : Decidable (chordRow i) := by
  unfold chordRow; infer_instance

private def chordBlockIndex (g i : Fin 8) : V :=
  ⟨(8 * g.val + i.val) % 64, by omega⟩

private lemma chordBlockPart0 : ∀ j : Fin 8, chordRow (chordBlockIndex 0 j) := by
  decide +kernel

private lemma chordBlockPart1 : ∀ j : Fin 8, chordRow (chordBlockIndex 1 j) := by
  decide +kernel

private lemma chordBlockPart2 : ∀ j : Fin 8, chordRow (chordBlockIndex 2 j) := by
  decide +kernel

private lemma chordBlockPart3 : ∀ j : Fin 8, chordRow (chordBlockIndex 3 j) := by
  decide +kernel

private lemma chordBlockPart4 : ∀ j : Fin 8, chordRow (chordBlockIndex 4 j) := by
  decide +kernel

private lemma chordBlockPart5 : ∀ j : Fin 8, chordRow (chordBlockIndex 5 j) := by
  decide +kernel

private lemma chordBlockPart6 : ∀ j : Fin 8, chordRow (chordBlockIndex 6 j) := by
  decide +kernel

private lemma chordBlockPart7 : ∀ j : Fin 8, chordRow (chordBlockIndex 7 j) := by
  decide +kernel

private lemma chordBlockAll (x : V) : chordRow x := by
  let g : Fin 8 := ⟨x.val / 8, by have := x.isLt; omega⟩
  let j : Fin 8 := ⟨x.val % 8, by omega⟩
  have h : chordBlockIndex g j = x := by
    apply Fin.ext; dsimp [chordBlockIndex, g, j]
    have := x.isLt; omega
  rw [← h]
  have all (c : Fin 8) : ∀ t : Fin 8, chordRow (chordBlockIndex c t) := by
    fin_cases c
    · exact chordBlockPart0
    · exact chordBlockPart1
    · exact chordBlockPart2
    · exact chordBlockPart3
    · exact chordBlockPart4
    · exact chordBlockPart5
    · exact chordBlockPart6
    · exact chordBlockPart7
  exact all g j

private lemma allChords : ∀ i j : V, chord i j :=
  chordBlockAll

private def firstPointBits (i : Fin 3) : ℕ :=
  ![0x1716684880280224, 0x3a78a800000a222c6cc0300000000000000003c511,
      0x4cc8e2008900000108d380000000000000000000008cf8c]
    i

private def firstPoint (x : F) : V :=
  let n : ℕ := x.val
  let h : Fin 3 := ⟨(n / 27) % 3, by omega⟩
  let t := (firstPointBits h >>> (7 * (n % 27))) % 128
  ⟨t % 64, by omega⟩

private def ticket (x y : F) : V :=
  let i := firstPoint x
  if cy i = y then i else sm 7 i

private lemma pointCert :
    (∀ x y : F,
        power y 2 = sub (power x 3) x →
          let i := ticket x y
          i ≠ 0 ∧ cx i = x ∧ cy i = y) ∧
      (∀ i : V,
        i ≠ 0 →
          power (cy i) 2 = sub (power (cx i) 3) (cx i) ∧ ticket (cx i) (cy i) = i) :=
  by decide +kernel

private lemma curve :
    (∀ x y : F, power y 2 = sub (power x 3) x ↔ ∃ i : V, i ≠ 0 ∧ cx i = x ∧ cy i = y) ∧
      (∀ i j : V, i ≠ 0 → j ≠ 0 → cx i = cx j → cy i = cy j → i = j) := by
  constructor
  · intro x y; constructor
    · intro h; exact ⟨ticket x y, pointCert.1 x y h⟩
    · rintro ⟨i, hi, rfl, rfl⟩; exact (pointCert.2 i hi).1
  · intro i j hi hj hx hy
    have e : ticket (cx i) (cy i) = ticket (cx j) (cy j) := by rw [hx, hy]
    exact (pointCert.2 i hi).2.symm.trans (e.trans (pointCert.2 j hj).2)

private def perm (g : Fin 12) (i : V) : V :=
  let l := g.val % 4
  let r := g.val / 4
  let x := i.val % 8
  let y := i.val / 8
  let u : ℕ → ℕ → V := fun x y => ⟨x % 8 + 8 * (y % 8), by omega⟩
  let v :=
    if l = 0 then i
    else
      if l = 1 then u (6 * x + 7 * y) (5 * x + 2 * y)
      else if l = 2 then u (7 * x) (7 * y) else u (2 * x + y) (3 * x + 6 * y)
  let a := v.val % 8
  let b := v.val / 8
  if r = 0 then v else if r = 1 then u (7 * b) (a + 7 * b) else u (7 * a + b) (7 * a)

private def scale (g : Fin 12) : F :=
  power 42 (g.val % 4)

private def shift (g : Fin 12) : F :=
  ⟨g.val / 4, by omega⟩

private lemma action :
    (∀ g : Fin 12, perm g 0 = 0) ∧
      (∀ g : Fin 12,
          ∀ i : V,
            i ≠ 0 →
              perm g i ≠ 0 ∧
                cx (perm g i) = add (mul (power (scale g) 2) (cx i)) (shift g) ∧
                  cy (perm g i) = mul (power (scale g) 3) (cy i)) ∧
        (∀ i : V, i ≠ 0 → cx (sm 5 i) = power (cx i) 9 ∧ cy (sm 5 i) = power (cy i) 9) ∧
          (∀ g h : Fin 12, ∃ k : Fin 12, ∀ i : V, perm g (perm h i) = perm k i) ∧
            (∀ i : V, perm 0 i = i) ∧
              (∀ x : F, power x 4 = 1 ↔ ∃ j : Fin 4, x = power 42 j.val) ∧
                (∀ j : Fin 4, power 42 j.val ≠ 0) :=
  by decide +kernel

private def ordSet (k : ℕ) : Finset V :=
  univ.filter fun i => sm k i = 0 ∧ sm (k / 2) i ≠ 0

private def orb (i : V) : Finset V :=
  univ.image fun g : Fin 12 => perm g i

private def both (i : V) : Finset V :=
  orb i ∪ orb (sm 5 i)

private def gens (i : V) : Finset V :=
  univ.image fun j : Fin 4 => sm (2 * j.val + 1) i

private def subOrb (i : V) : Finset (Finset V) :=
  (orb i).image gens

private lemma sizes :
    ∀ j : Fin 3,
      let k := 2 ^ (j.val + 1)
      let pts := ordSet k
      pts.card = ![3, 12, 48] j ∧
        (pts.image orb).card = ![1, 1, 4] j ∧
          (pts.image both).card = ![1, 1, 2] j ∧
            (pts.image gens).card = ![3, 6, 12] j ∧
              (pts.image subOrb).card = ![1, 1, 2] j ∧
                (∀ i ∈ pts,
                    (orb i).card = ![3, 12, 12] j ∧
                      (both i).card = ![3, 12, 24] j ∧
                        (subOrb i).card = ![3, 6, 6] j ∧ gens (sm 5 i) = gens i) ∧
                  (pts.filter fun i => sm 5 i = i).card = ![3, 12, 0] j :=
  by decide +kernel

private def X (i : V) : K :=
  dec (cx i)

private def Y (i : V) : K :=
  dec (cy i)

private lemma affine (x y : K) :
    y ^ 2 = x ^ 3 - x ↔ ∃! i : V, i ≠ 0 ∧ X i = x ∧ Y i = y := by
  obtain ⟨a, rfl⟩ := inverse.2.surjective x; obtain ⟨b, rfl⟩ := inverse.2.surjective y
  rw [← (pwE b).1, ← (pwE a).2.1, ← subE, inverse.1.injective.eq_iff, curve.1]
  constructor
  · rintro ⟨i, hi, hx, hy⟩; refine ⟨i, ⟨hi, congrArg dec hx, congrArg dec hy⟩, ?_⟩
    rintro j ⟨hj, jx, jy⟩
    exact
      curve.2 j i hj hi ((inverse.1.injective jx).trans hx.symm)
        ((inverse.1.injective jy).trans hy.symm)
  · rintro ⟨i, ⟨hi, hx, hy⟩, _⟩
    exact ⟨i, hi, inverse.1.injective hx, inverse.1.injective hy⟩

private lemma geometric (i j : V) :
    let k := plus i j
    if i = 0 then k = j
    else
      if j = 0 then k = i
      else
        if X i = X j ∧ Y i = -Y j then k = 0
        else
          k ≠ 0 ∧
            ∃ l : K,
              (if X i = X j then l * (2 * Y i) = -1 else l * (X j - X i) = Y j - Y i) ∧
                X k = l ^ 2 - X i - X j ∧ Y k = l * (X i - X k) - Y i := by
  intro k; have h := allChords i j
  change
    (if i = 0 then k = j
    else
      if j = 0 then k = i else if cx i = cx j ∧ cy i = neg (cy j) then k = 0 else _) at h
  simp only [X, Y, ← negE (cy j), inverse.1.injective.eq_iff]
  by_cases a : i = 0
  · simp only [a, ↓reduceIte] at h ⊢; exact h
  simp only [a, ↓reduceIte] at h ⊢
  by_cases b : j = 0
  · simp only [b, ↓reduceIte] at h ⊢; exact h
  simp only [b, ↓reduceIte] at h ⊢
  by_cases c : cx i = cx j ∧ cy i = neg (cy j)
  · simp only [c, ↓reduceIte] at h ⊢; exact h
  · simp only [c, ↓reduceIte] at h ⊢
    obtain ⟨nz, slope, hx, hy⟩ := h; refine ⟨nz, dec (lap i j), ?_, ?_, ?_⟩
    · by_cases e : cx i = cx j
      · simp only [e, ↓reduceIte] at slope ⊢; have z := congrArg dec slope
        rw [(fieldOps.1 ..).2, (fieldOps.1 ..).2,
          show dec 2 = (2 : K) by
        decide +kernel] at z
        exact z.trans (by decide +kernel)
      · simp only [e, ↓reduceIte] at slope ⊢; have z := congrArg dec slope
        simpa only [(fieldOps.1 ..).2, subE] using z
    · have z := congrArg dec hx; simpa only [subE, (pwE _).1] using z
    · have z := congrArg dec hy; simpa only [subE, (fieldOps.1 ..).2] using z

private lemma acts (g : Fin 12) (i : V) (hn : i ≠ 0) :
    perm g i ≠ 0 ∧
      X (perm g i) = (dec (scale g)) ^ 2 * X i + dec (shift g) ∧
        Y (perm g i) = (dec (scale g)) ^ 3 * Y i := by
  obtain ⟨h, a, b⟩ := action.2.1 g i hn; refine ⟨h, ?_, ?_⟩
  · change dec (cx (perm g i)) = _
    rw [a, (fieldOps.1 ..).1, (fieldOps.1 ..).2, (pwE _).1]; rfl
  · change dec (cy (perm g i)) = _; rw [b, (fieldOps.1 ..).2, (pwE _).2.1]; rfl

private lemma fr (i : V) (h : i ≠ 0) : X (sm 5 i) = (X i) ^ 9 ∧ Y (sm 5 i) = (Y i) ^ 9 := by
  obtain ⟨a, b⟩ := action.2.2.1 i h; unfold X Y; rw [a, b, (pwE _).2.2, (pwE _).2.2]
  exact ⟨rfl, rfl⟩

private lemma fourth (i : F) : dec (power i 4) = (dec i) ^ 4 :=
  (by decide +kernel : ∀ j : F, dec (power j 4) = (dec j) ^ 4) i

private lemma paramCode :
    ∀ i j : F,
      (power i 4 = 1 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ↔
        ∃ g : Fin 12, scale g = i ∧ shift g = j :=
  by decide +kernel

private lemma pars (x u : K) :
    (x ^ 4 = 1 ∧ (u = 0 ∨ u = 1 ∨ u = -1)) ↔
      ∃ g : Fin 12, dec (scale g) = x ∧ dec (shift g) = u := by
  obtain ⟨i, rfl⟩ := inverse.2.surjective x; obtain ⟨j, rfl⟩ := inverse.2.surjective u
  have e4 : ((dec i) ^ 4 = 1) ↔ power i 4 = 1 := by
    rw [← fourth, ← fieldOps.2.2.2.1]
    exact inverse.1.injective.eq_iff
  have e0 : (dec j = 0) ↔ j = 0 := by
    rw [← fieldOps.2.2.1]
    exact inverse.1.injective.eq_iff
  have e1 : (dec j = 1) ↔ j = 1 := by
    rw [← fieldOps.2.2.2.1]
    exact inverse.1.injective.eq_iff
  have e2 : (dec j = -1) ↔ j = 2 := by
    rw [← fieldOps.2.2.2.2.1]
    exact inverse.1.injective.eq_iff
  simpa only [e4, e0, e1, e2, inverse.1.injective.eq_iff] using
    (show
      (power i 4 = 1 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ↔ ∃ g : Fin 12, scale g = i ∧ shift g = j
      from paramCode i j)

private lemma expansion :
    ∀ i : F,
      let z := dec 3
      dec i =
        (i.val % 3 : ℕ) + ((i.val / 3 % 3 : ℕ) : K) * z +
            ((i.val / 9 % 3 : ℕ) : K) * z ^ 2 +
          ((i.val / 27 : ℕ) : K) * z ^ 3 :=
  by decide +kernel

set_option maxHeartbeats 2000000 in
-- Elaborating the field identification and the chord law unfolds two quadratic algebras.
/-- **Eight-torsion generators and cyclic subgroups in characteristic three.**
On $E:y^2=x^3-x$ over $\mathbf F_9$, let $H$ consist of the twelve maps
$(x,y)\mapsto(\lambda^2x+r,\lambda^3y)$ with $\lambda^4=1$, $r\in\mathbf F_3$.
They fix the point at infinity. At exact orders two and four the group acts
transitively on three and twelve points, respectively, all rational over
$\mathbf F_9$. At exact order eight its orbits on the 48 generators have sizes
$12,12,12,12$. Adjoining ninth-power Frobenius gives two orbits of size $24$.
The twelve cyclic subgroups of order eight form two $H$-orbits of size six.
Frobenius stabilizes each subgroup but fixes none of its generators.

Work in $\mathbf F_{81}=\mathbf F_3[w]/(w^4+w+2)$. The affine equation has
63 solutions. Together with infinity they are indexed by
$(a,b)\in(\mathbf Z/8)^2$; the chord and tangent equations verify coordinatewise
addition on these indices. All are killed by eight, so they exhaust geometric
eight-torsion since eight is prime to the characteristic. The ninth-power map
acts by multiplication by five on the indices. Odd multiples of a generator
identify the same cyclic subgroup. Translations in the coordinate $x$ here are
not translations by points of the elliptic curve.

Source: posed as exercises in V. Stojanoska, [Problems about formal groups and cohomology theories](https://swc-math.github.io/aws/2019/2019StojanoskaProblems.pdf#page=3),
Problem 14(a),(c), pp. 2–3, and Problem 31, p. 6. The curve and scaling actions
are from the exercises; the additional coordinate translations, division points
and joint orbit counts are derived here. -/
public theorem
  frobenius_and_automorphism_orbits_on_eight_torsion_in_characteristic_three :
    let Q := QuadraticAlgebra (ZMod 3) 2 0
    let K := QuadraticAlgebra Q (1 + QuadraticAlgebra.omega) 0
    let plus (i j : Fin 64) : Fin 64 :=
      ⟨(i.val % 8 + j.val % 8) % 8 + 8 * ((i.val / 8 + j.val / 8) % 8), by omega⟩
    let sm (k : ℕ) (i : Fin 64) : Fin 64 :=
      ⟨(k * (i.val % 8)) % 8 + 8 * ((k * (i.val / 8)) % 8), by omega⟩
    (∀ a : K, a ≠ 0 → IsUnit a) ∧
      ∃ d : Fin 81 ≃ K,
        d 3 ^ 4 + d 3 + 2 = 0 ∧
          (∀ i : Fin 81,
              let z := d 3
              d i =
                (i.val % 3 : ℕ) + ((i.val / 3 % 3 : ℕ) : K) * z +
                    ((i.val / 9 % 3 : ℕ) : K) * z ^ 2 +
                  ((i.val / 27 : ℕ) : K) * z ^ 3) ∧
            ∃ x y : Fin 64 → K,
              ∃ p : Fin 12 → Fin 64 → Fin 64,
                ∃ lam r : Fin 12 → K,
                  (∀ a b : K,
                      b ^ 2 = a ^ 3 - a ↔ ∃! i : Fin 64, i ≠ 0 ∧ x i = a ∧ y i = b) ∧
                    (∀ i j : Fin 64,
                        let k := plus i j
                        if i = 0 then k = j
                        else
                          if j = 0 then k = i
                          else
                            if x i = x j ∧ y i = -y j then k = 0
                            else
                              k ≠ 0 ∧
                                ∃ l : K,
                                  (if x i = x j then l * (2 * y i) = -1
                                    else l * (x j - x i) = y j - y i) ∧
                                    x k = l ^ 2 - x i - x j ∧
                                      y k = l * (x i - x k) - y i) ∧
                      (∀ a b : K,
                          (a ^ 4 = 1 ∧ (b = 0 ∨ b = 1 ∨ b = -1)) ↔
                            ∃ g : Fin 12, lam g = a ∧ r g = b) ∧
                        (∀ g : Fin 12, p g 0 = 0) ∧
                          (∀ g : Fin 12,
                              ∀ i : Fin 64,
                                i ≠ 0 →
                                  p g i ≠ 0 ∧
                                    x (p g i) = (lam g) ^ 2 * x i + r g ∧
                                      y (p g i) = (lam g) ^ 3 * y i) ∧
                            (∀ i : Fin 64,
                                i ≠ 0 → x (sm 5 i) = (x i) ^ 9 ∧ y (sm 5 i) = (y i) ^ 9) ∧
                              (∀ g h : Fin 12,
                                  ∃ k : Fin 12, ∀ i : Fin 64, p g (p h i) = p k i) ∧
                                (∀ i, p 0 i = i) ∧
                                  ∀ j : Fin 3,
                                    let k := 2 ^ (j.val + 1)
                                    let pts : Finset (Fin 64) :=
                                      univ.filter fun i => sm k i = 0 ∧ sm (k / 2) i ≠ 0
                                    let H (i : Fin 64) :=
                                      univ.image fun g : Fin 12 => p g i
                                    let J (i : Fin 64) := H i ∪ H (sm 5 i)
                                    let S (i : Fin 64) :=
                                      univ.image fun g : Fin 4 => sm (2 * g.val + 1) i
                                    let U (i : Fin 64) := (H i).image S
                                    pts.card = ![3, 12, 48] j ∧
                                      (pts.image H).card = ![1, 1, 4] j ∧
                                        (pts.image J).card = ![1, 1, 2] j ∧
                                          (pts.image S).card = ![3, 6, 12] j ∧
                                            (pts.image U).card = ![1, 1, 2] j ∧
                                              (∀ i ∈ pts,
                                                  (H i).card = ![3, 12, 12] j ∧
                                                    (J i).card = ![3, 12, 24] j ∧
                                                      (U i).card = ![3, 6, 6] j ∧
                                                        S (sm 5 i) = S i) ∧
                                                (pts.filter fun i => sm 5 i = i).card =
                                                  ![3, 12, 0] j := by
  intro Q K plus sm; let e : Fin 81 ≃ K := ⟨dec, enc, inverse.1, inverse.2⟩
  exact
    ⟨units, e, fieldOps.2.2.2.2.2, expansion, X, Y, perm, fun g => dec (scale g), fun g =>
      dec (shift g), affine, geometric, pars, action.1, acts, fr, action.2.2.2.1,
      action.2.2.2.2.1, sizes⟩


end SupersingularDivisionOrbits
