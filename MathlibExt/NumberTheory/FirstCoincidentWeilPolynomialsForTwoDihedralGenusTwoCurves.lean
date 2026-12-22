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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite-field comparisons of two genus-two Weil polynomials
-/
namespace DihedralSexticComparison
open Finset
private abbrev T :=
  Fin 12

private def prime : T → ℕ :=
  ![5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private instance instDihedralSexticPrime (t : T) : Fact (prime t).Prime :=
  ⟨by fin_cases t <;> decide⟩

private instance instDihedralSexticNeZero (t : T) : NeZero (prime t) :=
  ⟨(instDihedralSexticPrime t).out.ne_zero⟩

private abbrev B (t : T) :=
  ZMod (prime t)

private def eta : T → ℕ :=
  ![2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 3, 2]

private abbrev K (t : T) :=
  QuadraticAlgebra (B t) (eta t) 0

private def f {R : Type*} [Ring R] (i : Fin 2) (x : R) : R :=
  if i = 0 then x ^ 6 + 3 * x ^ 5 + 15 * x ^ 4 - 20 * x ^ 3 + 60 * x ^ 2 - 60 * x + 28
  else x ^ 6 + 6 * x ^ 5 - 15 * x ^ 4 + 20 * x ^ 3 - 15 * x ^ 2 + 6 * x - 1

private def coeff (i : Fin 2) : Fin 7 → ℤ :=
  if i = 0 then ![28, -60, 60, -20, 15, 3, 1] else ![-1, 6, -15, 20, -15, 6, 1]

private def op (t : T) (x y : ℕ) (u : ℕ × ℕ) (k : ℤ) : ℕ × ℕ :=
  let p := prime t
  let w := eta t
  let m : ℕ := (k % p).toNat
  ((u.1 * x + w * u.2 * y + m) % p, (u.1 * y + u.2 * x) % p)

private def evalPair (t : T) (i : Fin 2) (x y : ℕ) : ℕ × ℕ :=
  (List.range 7).foldl (fun u k => op t x y u (coeff i ⟨(6 - k) % 7, by omega⟩)) (0, 0)

private def baseEval (t : T) (i : Fin 2) (x : Fin (prime t)) : ℕ :=
  (evalPair t i x.val 0).1

private def myNorm (t : T) (v : ℕ × ℕ) : ℕ :=
  (v.1 ^ 2 + prime t - ((eta t * v.2 ^ 2) % prime t)) % prime t

private def char (t : T) (u : ℕ) : ℤ :=
  if u % prime t = 0 then 0 else if (u ^ ((prime t - 1) / 2)) % prime t = 1 then 1 else -1

private def n1 (t : T) (i : Fin 2) : ℤ :=
  prime t + 2 + (∑ x : Fin (prime t), char t (baseEval t i x))

private def n2 (t : T) (i : Fin 2) : ℤ :=
  (prime t : ℤ) ^ 2 + 2 +
    (∑ x : Fin (prime t), ∑ y : Fin (prime t), char t (myNorm t (evalPair t i x y)))

private def tr (t : T) (i : Fin 2) : ℤ :=
  prime t + 1 - n1 t i

private def second (t : T) (i : Fin 2) : ℤ :=
  ((tr t i) ^ 2 - (prime t : ℤ) ^ 2 - 1 + n2 t i) / 2

private def seq (p a b : ℤ) (k : ℕ) : ℤ :=
  let init : ℤ × ℤ × ℤ × ℤ := (4, a, a ^ 2 - 2 * b, a ^ 3 - 3 * a * b + 3 * p * a)
  (Nat.iterate
      (fun (v : ℤ × ℤ × ℤ × ℤ) =>
        (v.2.1, v.2.2.1, v.2.2.2,
          a * v.2.2.2 - b * v.2.2.1 + p * a * v.2.1 - p ^ 2 * v.1))
      k init).1

private def a0 : Fin 12 → Fin 2 → ℤ :=
  ![![0, 0], ![0, -6], ![0, 0], ![2, -12], ![0, 0], ![0, 8], ![0, 0], ![0, 0], ![0, 0],
    ![-10, -12], ![0, 0], ![0, -16]]

private def b0 : Fin 12 → Fin 2 → ℤ :=
  ![![-5, 10], ![-2, 19], ![22, 22], ![-9, 61], ![-17, 34], ![-26, 45], ![46, 46],
    ![-29, 58], ![46, 46], ![63, 85], ![82, 82], ![22, 150]]

private def least : Fin 12 → ℕ :=
  ![3, 3, 1, 2, 3, 6, 1, 3, 1, 2, 1, 2]

private def s1 (t : T) (i : Fin 2) : ℤ :=
  (prime t : ℤ) + 1 - a0 t i

private def s2 (t : T) (i : Fin 2) : ℤ :=
  (prime t : ℤ) ^ 2 + 1 + 2 * b0 t i - (a0 t i) ^ 2

private lemma baseCounts (t : T) : ∀ i : Fin 2, n1 t i = s1 t i := by
  fin_cases t <;> decide +kernel

private lemma pointCounts (t : T) : ∀ i : Fin 2, n2 t i = s2 t i := by
  fin_cases t <;> decide +kernel

private def encode (t : T) (u : ℕ × ℕ) : K t :=
  ⟨(u.1 : ℕ), (u.2 : ℕ)⟩

private lemma liftNat (t : T) (n : ℕ) : ((n % prime t : ℕ) : B t) = (n : B t) := by simp

private lemma liftInt (t : T) (n : ℤ) :
    (((n % (prime t) : ℤ).toNat : ℕ) : B t) = (n : B t) := by
  have hn : 0 ≤ n % (prime t : ℤ) :=
    Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, ZMod.intCast_mod]

private lemma opE (t : T) (x y : ℕ) (u : ℕ × ℕ) (k : ℤ) :
    encode t (op t x y u k) = encode t u * encode t (x, y) + k := by
  ext <;> dsimp [op, encode] <;> simp only [liftNat, liftInt, Nat.cast_add, Nat.cast_mul]
  ring

private lemma evalE (t : T) (i : Fin 2) (x y : ℕ) :
    encode t (evalPair t i x y) = f i (encode t (x, y)) := by
  have aux (l : List ℕ) (u : ℕ × ℕ) :
    encode t (l.foldl (fun v k => op t x y v (coeff i ⟨(6 - k) % 7, by omega⟩)) u) =
      l.foldl
        (fun (v : K t) k => v * encode t (x, y) + (coeff i ⟨(6 - k) % 7, by omega⟩ : ℤ))
        (encode t u) := by
    induction l generalizing u with
    | nil => rfl
    | cons k l ih => simp only [List.foldl_cons, ih, opE]
  unfold evalPair; rw [aux, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by
  decide]
  fin_cases i <;> dsimp [f, coeff, List.foldl] <;> norm_num [encode] <;> ring

private lemma normE (t : T) (u : ℕ × ℕ) :
    ((myNorm t u : ℕ) : B t) =
      (encode t u).re ^ 2 - (eta t : B t) * (encode t u).im ^ 2 := by
  have le : (eta t * u.2 ^ 2) % prime t ≤ u.1 ^ 2 + prime t := by
    have := Nat.mod_lt (eta t * u.2 ^ 2) (Nat.pos_of_ne_zero (NeZero.ne (prime t))); omega
  unfold myNorm
  rw [liftNat, Nat.cast_sub le, Nat.cast_add, liftNat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow]
  simp [encode]

private def extPair (p a b : ℤ) (k : ℕ) : ℤ × ℤ :=
  (seq p a b k, ((seq p a b k) ^ 2 - seq p a b (2 * k)) / 2)

private lemma meet :
    ∀ t : T,
      ∀ u : Fin 24,
        let k := u.val + 1
        (extPair (prime t) (a0 t 0) (b0 t 0) k = extPair (prime t) (a0 t 1) (b0 t 1) k ↔
          least t ∣ k) :=
  by decide +kernel

private def sgn (t : T) (x : B t) : ℤ :=
  char t x.val

private lemma valsE (t : T) (i : Fin 2) (a b : Fin (prime t)) :
    sgn t
        ((f i (encode t (a.val, b.val))).re ^ 2 -
          (eta t : B t) * (f i (encode t (a.val, b.val))).im ^ 2) =
      char t (myNorm t (evalPair t i a b)) :=
  by rw [← evalE, ← normE]; unfold sgn char; simp [ZMod.val_natCast, Nat.pow_mod]

private lemma baseE (t : T) (i : Fin 2) (a : Fin (prime t)) :
    sgn t (f i (a.val : B t)) = char t (baseEval t i a) := by
  have h := congrArg QuadraticAlgebra.re (evalE t i a.val 0)
  let g := algebraMap (B t) (K t)
  have m : (encode t (a.val, 0)) = g (a.val : B t) := by ext <;> simp [encode, g]
  have mp (z : B t) : f i (g z) = g (f i z) := by
    fin_cases i <;> simp [f, g, map_ofNat, map_pow, map_add, map_mul, map_sub]
  rw [m, mp] at h; change (((baseEval t i a : ℕ) : B t)) = f i (a.val : B t) at h
  rw [← h]; unfold sgn char; simp [ZMod.val_natCast, Nat.pow_mod]

private lemma n1real (t : T) (i : Fin 2) :
    (prime t : ℤ) + 2 + (∑ x : Fin (prime t), sgn t (f i (x.val : B t))) = s1 t i := by
  simp only [baseE]; simpa only [n1, Nat.cast_add, Nat.cast_ofNat] using baseCounts t i

private lemma n2real (t : T) (i : Fin 2) :
    (prime t : ℤ) ^ 2 + 2 +
        (∑ x : Fin (prime t),
          ∑ y : Fin (prime t),
            let z := f i (encode t (x.val, y.val))
            sgn t (z.re ^ 2 - (eta t : B t) * z.im ^ 2)) =
      s2 t i :=
  by simp only [valsE]; simpa only [n2] using pointCounts t i

private lemma character (t : T) :
    (∀ k : Fin (prime t),
        sgn t (k.val : B t) =
          if k.val = 0 then 0
          else if ∃ y : Fin (prime t), (y.val * y.val) % prime t = k.val then 1 else -1) ∧
      (∀ k : Fin (prime t), (k.val * k.val) % prime t ≠ eta t) :=
  by fin_cases t <;> decide +kernel

private lemma numbers (t : T) :
    (∀ i : Fin 2,
        (prime t : ℤ) + 1 - s1 t i = a0 t i ∧
          2 * b0 t i = (a0 t i) ^ 2 - (prime t : ℤ) ^ 2 - 1 + s2 t i) ∧
      (∀ d : Fin 24,
        extPair (prime t) (a0 t 0) (b0 t 0) (d.val + 1) =
            extPair (prime t) (a0 t 1) (b0 t 1) (d.val + 1) ↔
          least t ∣ d.val + 1) :=
  ⟨by fin_cases t <;> decide +kernel, meet t⟩

/-- **Extension degrees where two genus-two Weil polynomials agree.**
Use the smooth projective models of
$$C_1:y^2=x^6+3x^5+15x^4-20x^3+60x^2-60x+28,$$
$$C_2:y^2=x^6+6x^5-15x^4+20x^3-15x^2+6x-1.$$
For every prime $5\le p\le43$ compare their zeta numerators over $\mathbf F_{p^d}$.
The least positive degree of agreement is one at $11,23,31,41$; two at $13,37,43$;
three at $5,7,17,29$; and six at $19$. For $1\le d\le24$ the numerators agree
exactly when this degree divides $d$.

The monic sextics have two rational points at infinity and are squarefree at the
primes in question. Use the usual quadratic-character count for $y^2=f(x)$,
including the value zero for the character at zero. For the quadratic extension
use $\chi_{p^2}(z)=\chi_p(Nz)$, with $N(u+v\sqrt\eta)=u^2-\eta v^2$ and $\eta$ a
nonsquare. If the two counts for one curve are $N_1,N_2$, the genus-two numerator
is $1-aT+bT^2-paT^3+p^2T^4$ with $a=p+1-N_1$ and $2b=a^2-p^2-1+N_2$.
The same reciprocity and Newton identities apply after extension: if $s_d$ is
the sum of the $d$th powers of the four Frobenius roots, the two independent
coefficients are $s_d$ and $(s_d^2-s_{2d})/2$. At five both base counts are six,
but the quadratic-extension counts are 16 and 46. At nineteen the respective
linear traces are zero and eight; the quadratic coefficients are $-26$ and $45$.

Source: A. V. Sutherland, [Sato-Tate distributions](https://swc-math.github.io/aws/2016/2016SutherlandNotes.pdf#page=37),
Example 4.14, p. 37. The two curves are from the example. The character counts
and the bounded comparison after extension are derived here. -/
public theorem first_coincident_weil_polynomials_for_two_dihedral_genus_two_curves :
    let p : Fin 12 → ℕ := ![5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    let e : Fin 12 → ℕ := ![2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 3, 2]
    let m : Fin 12 → ℕ := ![3, 3, 1, 2, 3, 6, 1, 3, 1, 2, 1, 2]
    let f (R : Type) [Ring R] (i : Fin 2) (x : R) :=
      if i = 0 then x ^ 6 + 3 * x ^ 5 + 15 * x ^ 4 - 20 * x ^ 3 + 60 * x ^ 2 - 60 * x + 28
      else x ^ 6 + 6 * x ^ 5 - 15 * x ^ 4 + 20 * x ^ 3 - 15 * x ^ 2 + 6 * x - 1
    ∃ χ : (t : Fin 12) → ZMod (p t) → ℤ,
      ∃ a b : Fin 12 → Fin 2 → ℤ,
        (∀ t : Fin 12,
            (∀ k : Fin (p t),
                χ t (k.val : ZMod (p t)) =
                  if k.val = 0 then 0
                  else if ∃ y : Fin (p t), (y.val * y.val) % p t = k.val then 1 else -1) ∧
              ∀ k : Fin (p t), (k.val * k.val) % p t ≠ e t) ∧
          (∀ t i,
              let B := ZMod (p t)
              let K := QuadraticAlgebra B (e t) 0
              let n1 : ℤ := (p t : ℤ) + 2 + (∑ x : Fin (p t), χ t (f B i (x.val : B)))
              let n2 : ℤ :=
                (p t : ℤ) ^ 2 + 2 +
                  (∑ x : Fin (p t),
                    ∑ y : Fin (p t),
                      let z := f K i ⟨(x.val : B), (y.val : B)⟩
                      χ t (z.re ^ 2 - (e t : B) * z.im ^ 2))
              a t i = (p t : ℤ) + 1 - n1 ∧
                2 * b t i = (a t i) ^ 2 - (p t : ℤ) ^ 2 - 1 + n2) ∧
            (let pow (q a b : ℤ) (k : ℕ) :=
                (Nat.iterate
                    (fun (v : ℤ × ℤ × ℤ × ℤ) =>
                      (v.2.1, v.2.2.1, v.2.2.2,
                        a * v.2.2.2 - b * v.2.2.1 + q * a * v.2.1 - q ^ 2 * v.1))
                    k (4, a, a ^ 2 - 2 * b, a ^ 3 - 3 * a * b + 3 * q * a)).1
              ∀ t : Fin 12,
                ∀ d : Fin 24,
                  let k := d.val + 1
                  let cf (i : Fin 2) :=
                    (pow (p t) (a t i) (b t i) k,
                      ((pow (p t) (a t i) (b t i) k) ^ 2 -
                          pow (p t) (a t i) (b t i) (2 * k)) /
                        2)
                  cf 0 = cf 1 ↔ m t ∣ k) ∧
              a 0 0 = 0 ∧
                a 0 1 = 0 ∧
                  b 0 0 = -5 ∧
                    b 0 1 = 10 ∧ a 5 0 = 0 ∧ a 5 1 = 8 ∧ b 5 0 = -26 ∧ b 5 1 = 45 := by
  intro p e m f
  refine
    ⟨sgn, a0, b0, character, ?_, meet, by decide, by decide, by decide, by decide, by
      decide, by decide, by decide, by decide⟩
  intro t i B K n1 n2; have h : n1 = s1 t i := n1real t i
  have j : n2 = s2 t i := n2real t i; rw [h, j]
  exact ⟨((numbers t).1 i).1.symm, ((numbers t).1 i).2⟩


end DihedralSexticComparison
