/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine the least auxiliary primes for sixty-five definite quaternion discriminants -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def disc (i : Fin 65) : ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37, 41, 42, 43, 47, 53, 59, 61, 66, 67, 70,
      71, 73, 78, 79, 83, 89, 97, 101, 102, 103, 105, 107, 109, 110, 113, 114, 127, 130, 131,
      137, 138, 139, 149, 151, 154, 157, 163, 165, 167, 170, 173, 174, 179, 181, 182, 186,
      190, 191, 193, 195, 197, 199]
    i

private def q (i : Fin 65) : ℕ :=
  ![3, 7, 7, 23, 23, 7, 7, 7, 31, 31, 43, 7, 23, 7, 43, 23, 7, 23, 7, 7, 67, 23, 43, 79, 7,
      19, 23, 7, 7, 7, 7, 139, 7, 127, 23, 23, 3, 23, 43, 31, 67, 7, 23, 139, 7, 23, 31, 67,
      7, 47, 103, 7, 3, 7, 19, 31, 7, 11, 19, 43, 23, 47, 7, 31, 7]
    i

private def leg (n : ℤ) (p : ℕ) : ℤ :=
  if n % (p : ℤ) = 0 then 0 else if n ^ ((p - 1) / 2) % (p : ℤ) = 1 then 1 else -1

private def eligible (d t : ℕ) : Bool :=
  decide t.Prime && decide (t % 8 = (if d % 2 = 0 then 3 else 7)) &&
    d.primeFactorsList.all (fun p ↦ decide (p = 2 ∨ leg (-(t : ℤ)) p = -1))

private def oddPart (d : ℕ) : ℤ :=
  if d % 2 = 0 then -((d / 2 : ℕ) : ℤ) else -(d : ℤ)

private def sign (e : ℤ) : ℤ :=
  if e % 2 = 0 then 1 else -1

private def loc (d t p : ℕ) : ℤ :=
  if p = 2 then
    let u := -(t : ℤ);
    let v := oddPart d;
    sign (((u - 1) / 2) * ((v - 1) / 2) + (if d % 2 = 0 then (u * u - 1) / 8 else 0))
  else
    let a := if t = p then 1 else 0;
    let b := if p ∣ d then 1 else 0;
    let u := if t = p then (-1 : ℤ) else -(t : ℤ);
    let v := if p ∣ d then -((d / p : ℕ) : ℤ) else -(d : ℤ);
    sign (a * b * ((p - 1) / 2 : ℕ)) * (if b = 0 then 1 else leg u p) *
      (if a = 0 then 1 else leg v p)

private def distinct (d : ℕ) : Bool :=
  decide (Squarefree d) && decide (d.primeFactors.card % 2 = 1)

private def cert (n : ℕ) : Prop :=
  let i := Fin.ofNat 65 n;
  let d := disc i;
  let t := q i;
  eligible d t = true ∧
    (∀ j : Fin 140, j.val < t → eligible d j.val = false) ∧
      (∀ r : Fin 211, r.val.Prime → loc d t r.val = (if r.val ∣ d then -1 else 1)) ∧
        2 ≤ d ∧ d ≤ 210 ∧ 3 ≤ t ∧ t ≤ 139

private theorem certCC0 : ∀ t : Fin 4, cert (0 + t.val) := by unfold cert; decide +kernel

private theorem certCC1 : ∀ t : Fin 4, cert (4 + t.val) := by unfold cert; decide +kernel

private theorem certCC2 : ∀ t : Fin 4, cert (8 + t.val) := by unfold cert; decide +kernel

private theorem certCC3 : ∀ t : Fin 4, cert (12 + t.val) := by unfold cert; decide +kernel

private theorem certCC4 : ∀ t : Fin 4, cert (16 + t.val) := by unfold cert; decide +kernel

private theorem certCC5 : ∀ t : Fin 4, cert (20 + t.val) := by unfold cert; decide +kernel

private theorem certCC6 : ∀ t : Fin 4, cert (24 + t.val) := by unfold cert; decide +kernel

private theorem certCC7 : ∀ t : Fin 4, cert (28 + t.val) := by unfold cert; decide +kernel

private theorem certCC8 : ∀ t : Fin 4, cert (32 + t.val) := by unfold cert; decide +kernel

private theorem certCC9 : ∀ t : Fin 4, cert (36 + t.val) := by unfold cert; decide +kernel

private theorem certCC10 : ∀ t : Fin 4, cert (40 + t.val) := by unfold cert; decide +kernel

private theorem certCC11 : ∀ t : Fin 4, cert (44 + t.val) := by unfold cert; decide +kernel

private theorem certCC12 : ∀ t : Fin 4, cert (48 + t.val) := by unfold cert; decide +kernel

private theorem certCC13 : ∀ t : Fin 4, cert (52 + t.val) := by unfold cert; decide +kernel

private theorem certCC14 : ∀ t : Fin 4, cert (56 + t.val) := by unfold cert; decide +kernel

private theorem certCC15 : ∀ t : Fin 4, cert (60 + t.val) := by unfold cert; decide +kernel

private theorem certCC16 : ∀ t : Fin 1, cert (64 + t.val) := by unfold cert; decide +kernel

private theorem certC (n : ℕ) (hn : n ≤ 64) : cert n := by
  by_cases high : 64 ≤ n
  · let t : Fin 1 := ⟨n - 64, by omega⟩; have e : 64 + t.val = n := by dsimp [t]; omega
    exact e ▸ certCC16 t
  let b : Fin 16 := ⟨n / 4, by omega⟩; let t : Fin 4 := Fin.ofNat 4 n;
  have h : ∀ b : Fin 16, cert (4 * b.val + t.val) := by
    intro b; fin_cases b
    · exact certCC0 t
    · exact certCC1 t
    · exact certCC2 t
    · exact certCC3 t
    · exact certCC4 t
    · exact certCC5 t
    · exact certCC6 t
    · exact certCC7 t
    · exact certCC8 t
    · exact certCC9 t
    · exact certCC10 t
    · exact certCC11 t
    · exact certCC12 t
    · exact certCC13 t
    · exact certCC14 t
    · exact certCC15 t
  have e : 4 * b.val + t.val = n := by change 4 * (n / 4) + n % 4 = n; omega
  exact e ▸ h b

private theorem facts (i : Fin 65) :
    eligible (disc i) (q i) = true ∧
      (∀ j : Fin 140, j.val < q i → eligible (disc i) j.val = false) ∧
        (∀ r : Fin 211,
            r.val.Prime → loc (disc i) (q i) r.val = (if r.val ∣ disc i then -1 else 1)) ∧
          2 ≤ disc i ∧ disc i ≤ 210 ∧ 3 ≤ q i ∧ q i ≤ 139 :=
  by simpa only [cert, Fin.ofNat_val_eq_self] using certC i (by omega)

private theorem localC (i : Fin 65) (p : ℕ) (hp : p.Prime) :
    loc (disc i) (q i) p = if p ∣ disc i then -1 else 1 := by
  have h := facts i; by_cases le : p ≤ 210
  · exact h.2.2.1 ⟨p, by omega⟩ hp
  · have p2 : p ≠ 2 := by omega
    have ne : q i ≠ p := by omega
    have nd : ¬p ∣ disc i := by
      intro dv
      have e := Nat.le_of_dvd (show 0 < disc i by omega) dv; omega
    simp [loc, p2, ne, nd, sign]

/-- **Determine the least auxiliary primes for sixty-five definite quaternion discriminants**

The theorem fixes $65$ indexed pairs $(D,q)$. The values of $D$ are exactly the squarefree
integers $2\le D\le210$ with an odd number of prime factors. For each pair, $q$ is the least
natural number that is prime, satisfies $q\equiv3\pmod8$ if $D$ is even and $q\equiv7\pmod8$ if
$D$ is odd (that is, $-q\equiv5$, resp. $1\pmod8$), and has $(-q/p)=-1$ at every odd prime
$p\mid D$. Here $(n/p)$ is computed by Euler's criterion: it is $0$ if $p\mid n$, $1$ if
$n^{(p-1)/2}\equiv1\pmod p$, and $-1$ otherwise.

For each pair and each prime $p$, write $-q=p^{\alpha}u$ and $-D=p^{\beta}v$ with $p\nmid uv$.
The value $(-1)^{\alpha\beta(p-1)/2}(u/p)^{\beta}(v/p)^{\alpha}$ at odd $p$, and
$(-1)^{\varepsilon(u)\varepsilon(v)+\beta\omega(u)}$ at $p=2$, where $\varepsilon(u)=(u-1)/2$
and $\omega(u)=(u^2-1)/8$, is $-1$ when $p\mid D$ and $+1$ otherwise.

The pairs, grouped by $q$: $q=3$ for $D=2,110,170$; $q=7$ for
$D=3,5,13,17,19,31,41,47,59,61,73,83,89,97,101,103,131,139,157,167,173,181,195,199$; $q=11$ for
$D=182$; $q=19$ for $D=78,174,186$; $q=23$ for
$D=7,11,37,43,53,67,79,107,109,113,137,149,191$; $q=31$ for $D=23,29,127,151,179,197$; $q=43$
for $D=30,42,70,114,190$; $q=47$ for $D=163,193$; $q=67$ for $D=66,130,154$; $q=79$ for
$D=71$; $q=103$ for $D=165$; $q=127$ for $D=105$; $q=139$ for $D=102,138$. Counted over the
indices, the values $q=3,7,11,19,23,31,43,47,67,79,103,127,139$ occur
$3,24,1,3,13,6,5,2,3,1,1,1,2$ times. Every $q$ is at most $139$; $q=139$ exactly when
$D=102$ or $D=138$, and $q>100$ exactly for $(D,q)=(102,139),(105,127),(138,139),(165,103)$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=248)
author edition v1.0.7u (5 August 2026), Exercise 14.9(b), p. 228, and Proposition 14.2.7 for
the ramification construction. Exercise 14.9(b) asks for a construction with prescribed
ramification; with $b=-D$, its conditions on $q$ are the ones above, and they make the definite
algebra $(-q,-D)$ have discriminant $D$. That link to quaternion algebras is not formalized
here. The finite specialization and least-prime multiplicities are derived here. -/
public theorem least_auxiliary_primes_for_sixty_five_definite_quaternion_discriminants :
    let disc (i : Fin 65) : ℕ :=
      ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37, 41, 42, 43, 47, 53, 59, 61, 66, 67,
          70, 71, 73, 78, 79, 83, 89, 97, 101, 102, 103, 105, 107, 109, 110, 113, 114, 127,
          130, 131, 137, 138, 139, 149, 151, 154, 157, 163, 165, 167, 170, 173, 174, 179, 181,
          182, 186, 190, 191, 193, 195, 197, 199]
        i
    let q (i : Fin 65) : ℕ :=
      ![3, 7, 7, 23, 23, 7, 7, 7, 31, 31, 43, 7, 23, 7, 43, 23, 7, 23, 7, 7, 67, 23, 43, 79,
          7, 19, 23, 7, 7, 7, 7, 139, 7, 127, 23, 23, 3, 23, 43, 31, 67, 7, 23, 139, 7, 23,
          31, 67, 7, 47, 103, 7, 3, 7, 19, 31, 7, 11, 19, 43, 23, 47, 7, 31, 7]
        i
    let leg (n : ℤ) (p : ℕ) : ℤ :=
      if n % (p : ℤ) = 0 then 0 else if n ^ ((p - 1) / 2) % (p : ℤ) = 1 then 1 else -1
    let eligible (d t : ℕ) : Bool :=
      decide t.Prime && decide (t % 8 = (if d % 2 = 0 then 3 else 7)) &&
        d.primeFactorsList.all (fun p ↦ decide (p = 2 ∨ leg (-(t : ℤ)) p = -1))
    let oddPart (d : ℕ) : ℤ := if d % 2 = 0 then -((d / 2 : ℕ) : ℤ) else -(d : ℤ)
    let sign (e : ℤ) : ℤ := if e % 2 = 0 then 1 else -1
    let loc (d t p : ℕ) : ℤ :=
      if p = 2 then
        let u := -(t : ℤ);
        let v := oddPart d;
        sign (((u - 1) / 2) * ((v - 1) / 2) + (if d % 2 = 0 then (u * u - 1) / 8 else 0))
      else
        let a := if t = p then 1 else 0;
        let b := if p ∣ d then 1 else 0;
        let u := if t = p then (-1 : ℤ) else -(t : ℤ);
        let v := if p ∣ d then -((d / p : ℕ) : ℤ) else -(d : ℤ);
        sign (a * b * ((p - 1) / 2 : ℕ)) * (if b = 0 then 1 else leg u p) *
          (if a = 0 then 1 else leg v p)
    let distinct (d : ℕ) : Bool :=
      decide (Squarefree d) && decide (d.primeFactors.card % 2 = 1)
    Finset.univ.image disc = (Finset.Icc 2 210).filter (fun d ↦ distinct d = true) ∧
      (∀ i : Fin 65,
          eligible (disc i) (q i) = true ∧
            (∀ t : ℕ, t < q i → eligible (disc i) t = false) ∧
              (∀ p : ℕ, p.Prime → loc (disc i) (q i) p = (if p ∣ disc i then -1 else 1)) ∧
                q i ≤ 139 ∧
                  (q i = 139 ↔ disc i = 102 ∨ disc i = 138) ∧
                    (100 < q i ↔
                      (disc i, q i) ∈
                        ([(102, 139), (105, 127), (138, 139), (165, 103)] : List (ℕ × ℕ)))) ∧
        (∀ j : Fin 13,
          (Finset.univ.filter
                (fun i : Fin 65 ↦
                  q i = ![3, 7, 11, 19, 23, 31, 43, 47, 67, 79, 103, 127, 139] j)).card =
            ![3, 24, 1, 3, 13, 6, 5, 2, 3, 1, 1, 1, 2] j) := by
  intro disc q leg eligible oddPart sign loc distinct
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro i; have h := facts i; have hi := h.2.2.2.2.2.2
  refine
    ⟨h.1, fun t ht ↦ h.2.1 ⟨t, by change t < MetaMathlibExt.q i at ht; omega⟩ ht, localC i,
      h.2.2.2.2.2.2, ?_⟩
  exact
    (by decide +kernel :
        ∀ i : Fin 65,
          (MetaMathlibExt.q i = 139 ↔
              MetaMathlibExt.disc i = 102 ∨ MetaMathlibExt.disc i = 138) ∧
            (100 < MetaMathlibExt.q i ↔
              (MetaMathlibExt.disc i, MetaMathlibExt.q i) ∈
                ([(102, 139), (105, 127), (138, 139), (165, 103)] : List (ℕ × ℕ))))
      i

end MetaMathlibExt
