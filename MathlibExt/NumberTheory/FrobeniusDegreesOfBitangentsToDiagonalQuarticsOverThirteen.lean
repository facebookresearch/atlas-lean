/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Frobenius degrees and contacts of diagonal quartic bitangents
-/
namespace DiagonalQuarticBitangents
open Finset
private abbrev T :=
  Fin 16

private abbrev L :=
  Fin 28

private def ex (t : T) : Fin 3 → ℕ :=
  ![0, t.val / 4, t.val % 4]

private def src (k : ℕ) : Fin 3 :=
  if k < 2 then 0 else 1

private def dst (k : ℕ) : Fin 3 :=
  if k = 0 then 1 else 2

private def step (t : T) (l : L) : L :=
  let a := t.val / 4
  let b := t.val % 4
  if h : l.val < 12 then
    let k := l.val / 4
    let d := 2 + ex t (dst k) + 4 - ex t (src k)
    ⟨4 * k + (l.val % 4 + d) % 4, by omega⟩
  else
    let z := l.val - 12
    ⟨12 + 4 * ((z / 4 + 4 - b) % 4) + (z % 4 + a + 4 - b) % 4, by omega⟩

private def deg (t : T) (l : L) : ℕ :=
  if step t l = l then 1 else if step t (step t l) = l then 2 else 4

private def closed (t : T) (d : ℕ) : ℕ :=
  ((univ : Finset L).filter fun l => deg t l = d).card / d

private def census (a b c : ℕ) : ℕ :=
  ((univ : Finset T).filter fun t =>
      closed t 1 = a ∧ closed t 2 = b ∧ closed t 4 = c).card

private lemma counts :
    (∀ t l, step t (step t (step t (step t l))) = l) ∧
      (∀ t, closed t 1 + 2 * closed t 2 + 4 * closed t 4 = 28) ∧
        census 0 2 6 = 6 ∧ census 4 0 6 = 6 ∧ census 8 10 0 = 3 ∧ census 16 6 0 = 1 :=
  by decide +kernel

private lemma square {K : Type*} [Field K] [CharP K 13] (a b u v w : K) (ha : a ≠ 0)
    (u0 : u ^ 2 = a + 1) (uv : 2 * u * v = 4) (mid : v ^ 2 + 2 * u * w = 6)
    (vw : 2 * v * w = 4) (w0 : w ^ 2 = b + 1) : a = 1 ∧ b = 1 := by
  have two : (2 : K) ≠ 0 := by exact (CharP.cast_eq_zero_iff K 13 2).not.mpr (by decide)
  have four : (4 : K) ≠ 0 := (CharP.cast_eq_zero_iff K 13 4).not.mpr (by decide)
  have nv : v ≠ 0 := by intro h; rw [h, mul_zero] at uv; exact four uv.symm
  have uw : u = w := by
    have z : (u - w) * (2 * v) = 0 := by linear_combination uv - vw
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (mul_ne_zero two nv))
  rw [← uw] at mid w0
  have e : 4 * ((u ^ 2 - 1) * (u ^ 2 - 2)) = 0 := by
    linear_combination (2 * u ^ 2) * mid - (u * v + 2) * uv
  have e' : (u ^ 2 - 1) * (u ^ 2 - 2) = 0 := (mul_eq_zero.mp e).resolve_left four
  rcases mul_eq_zero.mp e' with h | h
  · exfalso; apply ha; linear_combination h - u0
  · exact ⟨by linear_combination h - u0, by linear_combination h - w0⟩

private lemma ordinary {K : Type*} [Field K] (a b c x y : K) :
    c * a ^ 4 * x ^ 4 + c * b ^ 4 * y ^ 4 + c * (a * x + b * y) ^ 4 =
      2 * c * (a ^ 2 * x ^ 2 + a * b * x * y + b ^ 2 * y ^ 2) ^ 2 :=
  by ring

private lemma contacts {K : Type*} [Field K] [CharP K 13] (a b x y : K) :
    (a * x - 3 * b * y) * (a * x - 9 * b * y) =
      a ^ 2 * x ^ 2 + a * b * x * y + b ^ 2 * y ^ 2 := by
  have z : (13 : K) = 0 := CharP.cast_eq_zero K 13
  linear_combination (-a * b * x * y + 2 * b ^ 2 * y ^ 2) * z

private lemma frobenius {K : Type*} [Field K] (z c : K) (h : z ^ 4 = c) :
    z ^ 13 = z * c ^ 3 := by rw [← h]; ring

/-- **Bitangent fields of sixteen diagonal quartics over thirteen.**
For $0\le a,b\le3$, take the smooth plane quartic
$$X^4+2^aY^4+2^bZ^4=0\qquad\text{over }\mathbf F_{13}.$$
Count each closed bitangent once in its residue degree. Six coefficient choices
have no degree-one bitangent, two of degree two and six of degree four. Six have
four of degree one, none of degree two and six of degree four. Three have eight of
degree one and ten of degree two. The untwisted quartic has sixteen of degree one
and six of degree two. No identification by coordinate change is imposed.

Put $c=(1,2^a,2^b)$. The twelve hyperflex lines use two coordinates:
$X_i=\gamma X_j$ with $\gamma^4=-c_j/c_i$. Each touches at a single point rational
over the line field. The other sixteen are $Z=\alpha X+\beta Y$, with
$\alpha^4=c_0/c_2$, $\beta^4=c_1/c_2$. Restriction gives
$2c_2(\alpha^2X^2+\alpha\beta XY+\beta^2Y^2)^2$. Both contacts are rational over
the line field: the quadratic factors with slopes $3$ and $9$ after scaling.
Conversely, after scaling both variables and passing to an algebraic closure, a
square restriction has coefficients $u,v,w$ with $2uv=2vw=4$ and $v^2+2uw=6$.
The pure fourth powers give $u^2=1+A$, $w^2=1+B$, where $A,B$ are the nonzero
normalized original coefficients. These equations force $A=B=1$.

For $\eta^4=d$ the thirteenth power is $\eta d^3$. Since $2^3$ generates the
fourth roots of unity and $-1=2^6$, the hyperflex parameters over the pair $i,j$
advance by $2+e_j-e_i$ modulo four for $e=(0,a,b)$. The two ordinary parameters
advance by $-b$ and $a-b$ modulo four. Their orbit lengths give the residue degrees.

Source: K. Wickelgren, [Arizona Winter School: A¹-enumerative geometry](https://swc-math.github.io/aws/2019/2019WickelgrenNotes.pdf#page=34),
§5.2, Question 24, pp. 16–17. The source asks about arithmetic bitangents. The
sixteen quartics, their square restrictions and the finite orbit counts are derived here.
-/
public theorem frobenius_degrees_of_bitangents_to_diagonal_quartics_over_thirteen :
    (∀ (K : Type) [Field K] [CharP K 13] (a b u v w : K),
        a ≠ 0 →
          u ^ 2 = a + 1 →
            2 * u * v = 4 →
              v ^ 2 + 2 * u * w = 6 → 2 * v * w = 4 → w ^ 2 = b + 1 → a = 1 ∧ b = 1) ∧
      (∀ (K : Type) [Field K] [CharP K 13] (a b c x y : K),
          c * a ^ 4 * x ^ 4 + c * b ^ 4 * y ^ 4 + c * (a * x + b * y) ^ 4 =
              2 * c * (a ^ 2 * x ^ 2 + a * b * x * y + b ^ 2 * y ^ 2) ^ 2 ∧
            (a * x - 3 * b * y) * (a * x - 9 * b * y) =
                a ^ 2 * x ^ 2 + a * b * x * y + b ^ 2 * y ^ 2 ∧
              (a ^ 4 = c → a ^ 13 = a * c ^ 3)) ∧
        (2 ^ 3 : ZMod 13) = 8 ∧
          (8 : ZMod 13) ^ 4 = 1 ∧
            (8 : ZMod 13) ^ 2 ≠ 1 ∧
              (2 : ZMod 13) ^ 6 = -1 ∧
                ∃ p : Fin 16 → Fin 28 → Fin 28,
                  ∃ d : Fin 16 → Fin 28 → ℕ,
                    ∃ cnt : Fin 16 → ℕ → ℕ,
                      (∀ t l,
                          let a := t.val / 4
                          let b := t.val % 4
                          let e : Fin 3 → ℕ := ![0, a, b]
                          if l.val < 12 then
                            let k := l.val / 4
                            (p t l).val =
                              4 * k +
                                (l.val % 4 +
                                    (2 + e (if k = 0 then 1 else 2) + 4 -
                                      e (if k < 2 then 0 else 1))) %
                                  4
                          else
                            let z := l.val - 12
                            (p t l).val =
                              12 + 4 * ((z / 4 + 4 - b) % 4) + (z % 4 + a + 4 - b) % 4) ∧
                        (∀ t l,
                            p t (p t (p t (p t l))) = l ∧
                              d t l =
                                if p t l = l then 1
                                else if p t (p t l) = l then 2 else 4) ∧
                          (∀ t k,
                              cnt t k =
                                ((univ : Finset (Fin 28)).filter fun l =>
                                      d t l = k).card /
                                  k) ∧
                            (∀ t, cnt t 1 + 2 * cnt t 2 + 4 * cnt t 4 = 28) ∧
                              let f (a b c : ℕ) :=
                                ((univ : Finset (Fin 16)).filter fun t =>
                                    cnt t 1 = a ∧ cnt t 2 = b ∧ cnt t 4 = c).card
                              f 0 2 6 = 6 ∧
                                f 4 0 6 = 6 ∧
                                  f 8 10 0 = 3 ∧
                                    f 16 6 0 = 1 ∧ cnt 0 1 = 16 ∧ cnt 0 2 = 6 := by
  refine
    ⟨fun K _ _ => @square K _ _, fun K _ _ a b c x y =>
      ⟨ordinary .., contacts .., frobenius a c⟩, by decide, by decide, by decide, by
      decide, step, deg, closed, ?_, fun t l => ⟨counts.1 t l, rfl⟩, fun _ _ => rfl,
      counts.2.1, ?_⟩
  · decide +kernel
  · exact
      ⟨counts.2.2.1, counts.2.2.2.1, counts.2.2.2.2.1, counts.2.2.2.2.2, by
        decide +kernel, by decide +kernel⟩


end DiagonalQuarticBitangents
