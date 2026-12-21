/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Hidden degree-two and degree-four closed-point obstructions for unions of lines -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def extN (a b c r : ℕ) : ℕ :=
  (a + (if 2 ∣ r then 2 * b else 0) + (if 4 ∣ r then 4 * c else 0)) * (2 ^ r + 1)

private def target (r : ℕ) : ℕ :=
  1 + 2 ^ r + 2 ^ (2 * r) + 2 ^ (3 * r)

private def deg4 : Fin 4 → ℕ :=
  ![1, 2, 4, 8]

private def closed (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 1 then v 1 else (v r - v (r / 2)) / r

private def pass (a b c : ℕ) : Bool :=
  decide (a ≤ 5 ∧ a + 2 * b ≤ 17 ∧ a + 2 * b + 4 * c ≤ 257)

private def fails (a b c : ℕ) (i : Fin 4) : Bool :=
  decide (closed target (deg4 i) < closed (extN a b c) (deg4 i))

private def samples : Finset (Fin 6 × Fin 9 × Fin 65) :=
  univ.filter (fun t ↦ pass t.1.val t.2.1.val t.2.2.val)

private def bad (t : Fin 6 × Fin 9 × Fin 65) : Finset (Fin 4) :=
  univ.filter (fun i ↦ fails t.1.val t.2.1.val t.2.2.val i)

private theorem passes (a b c : ℕ) :
    (∀ i : Fin 4, extN a b c (deg4 i) ≤ target (deg4 i)) ↔ pass a b c = true := by
  simp only [pass, decide_eq_true_eq]; constructor
  · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2
    norm_num [extN, deg4, target] at h0 h1 h2; omega
  · rintro ⟨ha, hb, hc⟩ i; fin_cases i <;> norm_num [extN, deg4, target] <;> omega

private def limits (a b c : ℕ) : Prop :=
  (¬fails a b c 0 = true ∧
      ¬fails a b c 3 = true ∧ ¬(fails a b c 1 = true ∧ fails a b c 2 = true)) ∧
    closed (extN a b c) 2 ≤ closed target 2 + 6 ∧ closed (extN a b c) 4 ≤ closed target 4 + 20

private theorem bounds (a b c : ℕ) (h : pass a b c = true) : limits a b c := by
  have hs := h; simp only [pass, decide_eq_true_eq] at hs; let x : Fin 6 := ⟨a, by omega⟩;
  let y : Fin 9 := ⟨b, by omega⟩; let z : Fin 65 := ⟨c, by omega⟩
  exact
    (by unfold limits; decide +kernel :
        ∀ x : Fin 6,
          ∀ y : Fin 9, ∀ z : Fin 65, pass x.val y.val z.val = true → limits x.val y.val z.val)
      x y z h

/-- **Hidden degree-two and degree-four closed-point obstructions for unions of lines**

Compare a disjoint union of projective lines over the field of two elements with projective
three-space. There are $a,b,c$ components with constant fields of sizes $2,4,16$,
respectively. The point count over the extension of degree $r$ is
$(a+2b[2\mid r]+4c[4\mid r])(2^r+1)$. Checking degrees $1,2,4,8$ gives precisely
$a\le5$, $a+2b\le17$, and $a+2b+4c\le257$.

Of the 3002 triples, 2666 also pass all four exact-degree tests. Exactly 305 fail at degree
two only, and 31 fail at degree four only. The largest excesses are 6 and 20 respectively;
$(0,8,0)$ and $(0,0,64)$ witness the two kinds of failure. Projective three-space has
$15,35,1071,2104830$ closed points of these respective degrees. These four tests do not
suffice to conclude that an embedding exists.

Source: Bjorn Poonen, [Sieve methods for varieties over finite fields and arithmetic schemes](https://math.mit.edu/~poonen/papers/sieve.pdf#page=6),
author's version dated 7 January 2006, §8, pp. 5–6, for the closed-point obstruction. The disjoint
unions and census are derived here. -/
public theorem hidden_degree_two_and_four_closed_point_obstructions_for_unions_of_lines :
    let extN (a b c r : ℕ) : ℕ :=
      (a + (if 2 ∣ r then 2 * b else 0) + (if 4 ∣ r then 4 * c else 0)) * (2 ^ r + 1)
    let target (r : ℕ) : ℕ := 1 + 2 ^ r + 2 ^ (2 * r) + 2 ^ (3 * r)
    let deg4 : Fin 4 → ℕ := ![1, 2, 4, 8]
    let closed (v : ℕ → ℕ) (r : ℕ) : ℕ := if r = 1 then v 1 else (v r - v (r / 2)) / r
    let pass (a b c : ℕ) : Bool := decide (a ≤ 5 ∧ a + 2 * b ≤ 17 ∧ a + 2 * b + 4 * c ≤ 257)
    let fails (a b c : ℕ) (i : Fin 4) : Bool :=
      decide (closed target (deg4 i) < closed (extN a b c) (deg4 i))
    let samples : Finset (Fin 6 × Fin 9 × Fin 65) :=
      univ.filter (fun t ↦ pass t.1.val t.2.1.val t.2.2.val)
    let bad (t : Fin 6 × Fin 9 × Fin 65) : Finset (Fin 4) :=
      univ.filter (fun i ↦ fails t.1.val t.2.1.val t.2.2.val i)
    (∀ a b c : ℕ, (∀ i : Fin 4, extN a b c (deg4 i) ≤ target (deg4 i)) ↔ pass a b c = true) ∧
      (∀ i : Fin 4, closed target (deg4 i) = (![15, 35, 1071, 2104830] : Fin 4 → ℕ) i) ∧
        samples.card = 3002 ∧
          (samples.filter (fun t ↦ bad t = ∅)).card = 2666 ∧
            (samples.filter (fun t ↦ bad t = { 1 })).card = 305 ∧
              (samples.filter (fun t ↦ bad t = { 2 })).card = 31 ∧
                (∀ a b c : ℕ,
                    pass a b c = true →
                      (¬fails a b c 0 = true ∧
                          ¬fails a b c 3 = true ∧
                            ¬(fails a b c 1 = true ∧ fails a b c 2 = true)) ∧
                        closed (extN a b c) 2 ≤ closed target 2 + 6 ∧
                          closed (extN a b c) 4 ≤ closed target 4 + 20) ∧
                  (∃ t ∈ samples,
                      closed (extN t.1.val t.2.1.val t.2.2.val) 2 = closed target 2 + 6) ∧
                    (∃ t ∈ samples,
                        closed (extN t.1.val t.2.1.val t.2.2.val) 4 = closed target 4 + 20) ∧
                      bad (0, 8, 0) = { 1 } ∧ bad (0, 0, 64) = { 2 } := by
  intro extN target deg4 closed pass fails samples bad
  refine ⟨passes, ?_, ?_, ?_, ?_, ?_, bounds, ?_, ?_, ?_, ?_⟩
  · exact
      (by decide +kernel :
        ∀ i : Fin 4,
          MetaMathlibExt.closed MetaMathlibExt.target (MetaMathlibExt.deg4 i) =
            (![15, 35, 1071, 2104830] : Fin 4 → ℕ) i)
  · exact (by decide +kernel : MetaMathlibExt.samples.card = 3002)
  · exact
      (by decide +kernel :
        (MetaMathlibExt.samples.filter (fun t ↦ MetaMathlibExt.bad t = ∅)).card = 2666)
  · exact
      (by decide +kernel :
        (MetaMathlibExt.samples.filter (fun t ↦ MetaMathlibExt.bad t = { 1 })).card = 305)
  · exact
      (by decide +kernel :
        (MetaMathlibExt.samples.filter (fun t ↦ MetaMathlibExt.bad t = { 2 })).card = 31)
  · refine ⟨(1, 8, 0), ?_, ?_⟩
    · exact (by decide +kernel : (1, 8, 0) ∈ MetaMathlibExt.samples)
    · exact
        (by decide +kernel :
          MetaMathlibExt.closed (MetaMathlibExt.extN 1 8 0) 2 =
            MetaMathlibExt.closed MetaMathlibExt.target 2 + 6)
  · refine ⟨(1, 0, 64), ?_, ?_⟩
    · exact (by decide +kernel : (1, 0, 64) ∈ MetaMathlibExt.samples)
    · exact
        (by decide +kernel :
          MetaMathlibExt.closed (MetaMathlibExt.extN 1 0 64) 4 =
            MetaMathlibExt.closed MetaMathlibExt.target 4 + 20)
  · exact (by decide +kernel : MetaMathlibExt.bad (0, 8, 0) = { 1 })
  · exact (by decide +kernel : MetaMathlibExt.bad (0, 0, 64) = { 2 })

end MetaMathlibExt
