/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth

/-!
# Gaps between odd positions of admissible parity sequences

This module defines the parity alphabet `{O_L, E_R, O_R, E_L}`, the set `I` of admissible
sequences over it and the odd positions of a sequence (the positions of `O_L` and `O_R`), and
proves Proposition 7 of Hida: in an admissible sequence, consecutive odd positions are at
distance one or two.

The forbidden pairs of `I` include `(E_R, E_R)`, `(E_R, E_L)`, `(E_L, E_L)` and `(E_L, E_R)`, so
in an admissible sequence every `E_R` or `E_L` is followed by `O_L` or `O_R`. If the next odd
position after `p` is not `p + 1`, then position `p + 1` holds `E_R` or `E_L`, so `p + 2` is odd
and is the next odd position.

## References

* Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25 (2025),
  Article A78, Section 3 and Proposition 7.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The parity alphabet.** The parity alphabet consists of the four letters $O_L$, $E_R$, $O_R$
and $E_L$. The intermediate set $I$ linking the Stern–Brocot and Mallows representations is a set
of infinite sequences over this alphabet.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
inductive MallowsParityLetter
  | OL
  | ER
  | OR
  | EL
  deriving DecidableEq

/-- **The admissible parity sequences $I$.** The set $I$ consists of the infinite sequences
$x = (x_0, x_1, \dots)$ over the alphabet $\{O_L, E_R, O_R, E_L\}$ such that $x_0 = O_L$; no two
consecutive terms $(x_j, x_{j+1})$ form one of the pairs $(O_L, O_R)$, $(O_L, E_L)$,
$(E_R, E_L)$, $(E_R, E_R)$, $(O_R, O_L)$, $(O_R, E_R)$, $(E_L, E_L)$, $(E_L, E_R)$; $x$ is not
eventually constant equal to $O_L$, nor eventually constant equal to $O_R$; and no tail of $x$
is the periodic sequence $(O_L, E_R, O_L, E_R, \dots)$ or $(O_R, E_L, O_R, E_L, \dots)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
def mallowsAdmissible : Set (ℕ → MallowsParityLetter) :=
  {x | x 0 = .OL ∧
    (∀ j, (x j, x (j + 1)) ∉ [(.OL, .OR), (.OL, .EL), (.ER, .EL), (.ER, .ER), (.OR, .OL),
      (.OR, .ER), (.EL, .EL), (.EL, .ER)]) ∧
    (¬ ∃ j₀, ∀ j, j₀ ≤ j → x j = .OL) ∧ (¬ ∃ j₀, ∀ j, j₀ ≤ j → x j = .OR) ∧
    (¬ ∃ j₀, ∀ t, x (j₀ + 2 * t) = .OL ∧ x (j₀ + 2 * t + 1) = .ER) ∧
    (¬ ∃ j₀, ∀ t, x (j₀ + 2 * t) = .OR ∧ x (j₀ + 2 * t + 1) = .EL)}

/-- **Odd positions of a parity sequence.** Let $x = x_0 x_1 x_2 \cdots$ be an infinite sequence
over the parity alphabet $\{O_L, E_R, O_R, E_L\}$, and call a position $j \ge 0$ odd when
$x_j \in \{O_L, O_R\}$. For $i \ge 0$, the $i$-th odd position of $x$ is the $(i+1)$-st smallest
odd position of $x$, and it is $0$ by convention when $x$ has at most $i$ odd positions.

In the source, positions are numbered from $1$ and the odd positions are enumerated as
$o(1) < o(2) < \cdots$; the $i$-th odd position here is $o(i+1) - 1$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
noncomputable def mallowsOddIndex (x : ℕ → MallowsParityLetter) : ℕ → ℕ :=
  Nat.nth fun j => x j = .OL ∨ x j = .OR

/-- In an admissible sequence, a position that holds neither `O_L` nor `O_R` is followed by
`O_L` or `O_R`. -/
private theorem odd_succ_of_not_odd {x : ℕ → MallowsParityLetter} (hx : x ∈ mallowsAdmissible)
    {j : ℕ} (hj : ¬ (x j = .OL ∨ x j = .OR)) : x (j + 1) = .OL ∨ x (j + 1) = .OR := by
  have h := hx.2.1 j
  cases hxj : x j <;> cases hxj1 : x (j + 1) <;> simp_all

/-- **Gaps between odd letters of admissible sequences.** Let $x = x_0 x_1 x_2 \cdots$ be a
sequence in the admissible set $I$ over the letters $O_L$, $E_R$, $O_R$, $E_L$, and for
$i \ge 0$ let $p_i$ be the $i$-th position (counting from $0$) at which $x$ has one of the
letters $O_L$, $O_R$. Then for every $i \ge 0$, $p_{i+1} > p_i + 1$ holds if and only if
$p_{i+1} = p_i + 2$.

Since the positions increase, this says that consecutive positions of $O_L$ or $O_R$ are at
distance one or two.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 7 (`integers-2025-A78-prop-7`). -/
public theorem mallowsOddIndex_gap (x : ℕ → MallowsParityLetter)
    (hx : x ∈ mallowsAdmissible) (i : ℕ) :
    mallowsOddIndex x i + 1 < mallowsOddIndex x (i + 1) ↔
      mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 2 := by
  refine ⟨fun h => ?_, fun h => by omega⟩
  simp only [mallowsOddIndex] at h ⊢
  -- the position right after the `i`-th odd position is not odd
  have hnot : ¬ (x (mallowsOddIndex x i + 1) = .OL ∨ x (mallowsOddIndex x i + 1) = .OR) := by
    intro hq
    have := Nat.le_nth_of_lt_nth_succ h hq
    omega
  -- so the position after it is odd, and the next odd position is at most there
  have hq2 := odd_succ_of_not_odd hx hnot
  simp only [mallowsOddIndex] at hq2
  have hle := Nat.le_nth_of_lt_nth_succ (p := fun j => x j = .OL ∨ x j = .OR) (k := i)
    (a := Nat.nth (fun j => x j = .OL ∨ x j = .OR) i + 2)
  by_contra hc
  have := hle (by omega) hq2
  omega

end

end MetaMathlibExt
