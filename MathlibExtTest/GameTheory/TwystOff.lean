/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.TwystOff
import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.Tactic

/-!
**Contraction, asymmetric completions, and two-stack Wythoff moves.**
Check a zero completion, a nonpalindromic positive completion, and the actual legal options
when an internal pair is depleted. For positive natural stack sizes $a,b$, every ordinary
Wythoff move gives a legal contracted successor of the two-stack Twyst-off row.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §§1–2, rules and Theorems 1–3. The paper states the checks
at these places (not read; unverified): `TripleP 2 1 0` in §1, p. 2 ($(1,2)$ is P), with
contraction, p. 4, dropping the zero end; `TripleP 1 3 2` on p. 4, just before Theorem 2
($(1,3,2)$ is P by exhaustion); the three non-losing positions $(0,1,0)$, $(1,2,1)$, $(2,3,2)$
on p. 4, just before Theorem 2 (the only N palindromes $(a,a+1,a)$); the two option checks
are instances of the move and contraction rules, §1, pp. 3–4; and the Wythoff-move example
follows §1, p. 3 (a two-stack position is the Wythoff position $(a,b)$).
-/

namespace MathlibExtTest.GameTheory.TwystOff

open MathlibExt.GameTheory.TwystOff MetaMathlibExt

example : TripleP 2 1 0 ∧ TripleP 1 3 2 := by unfold TripleP; decide +kernel

example : [6, 2] ∈ options [3, 1, 4, 2] ∧ [3, 4] ∈ options [3, 2, 2, 4] ∧
    [3, 1, 1, 2] ∉ options [3, 1, 4, 2] := by decide +kernel

example : ¬ TripleP 0 1 0 ∧ ¬ TripleP 1 2 1 ∧ ¬ TripleP 2 3 2 := by
  unfold TripleP; decide +kernel

example (a b u v : ℕ) (h : wythoffTerminalMove 0 (a + 1, b + 1) (u, v)) :
    contract [u, v] ∈ options [a + 1, b + 1] := by
  rcases h.2 with ⟨hv, lt⟩ | ⟨hu, lt⟩ | ⟨k, hk, e₁, e₂⟩
  · change v = b + 1 at hv; subst v; exact cut_first _ lt
  · change u = a + 1 at hu; subst u; exact cut_last [a + 1] lt
  · have hraw := pair_raw (a + 1) (b + 1) (k - 1) [] (by dsimp at e₁ e₂; omega)
    rw [show a + 1 - (k - 1 + 1) = u by dsimp at e₁; omega,
      show b + 1 - (k - 1 + 1) = v by dsimp at e₂; omega] at hraw
    exact List.mem_map.mpr ⟨_, List.mem_append_right _ hraw, rfl⟩

end MathlibExtTest.GameTheory.TwystOff
