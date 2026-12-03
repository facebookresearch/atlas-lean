/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Partrec
public import MathlibExt.SetTheory.Determinacy.GaleStewart

/-!
# Finite games with a computable winning function (Kalmár)

Two players A and B alternately choose natural numbers for a fixed number `m` of moves,
A first, with perfect information; a computable function `W : ℕ^m → {A, B}` of the `m`
choices names the winner. As a Gale–Stewart game on `ℕ`, this is the game with payoff set
`S_W = { s ∈ ℕ^ℕ : W(s 0, …, s (m - 1)) = A }`, A playing as player I and B as player II.
By a theorem of Kalmár, building on Zermelo and Kőnig, exactly one of the two players has
a winning strategy in every such game; here every move has infinitely many options, unlike
Zermelo's finite case.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FiniteGameComputableWanted

open MathlibExt.SetTheory.Determinacy

/-- **Payoff set of a finite game.** For `m` moves and a winning function
`W : (Fin m → ℕ) → Bool` (`true` = A wins, `false` = B wins), the Gale–Stewart payoff set
`S_W = { s ∈ ℕ^ℕ : W(s 0, …, s (m - 1)) = A }`: the plays whose first `m` moves make `W`
return `true`. -/
def finiteGamePayoff (m : ℕ) (W : (Fin m → ℕ) → Bool) : Set (ℕ → ℕ) :=
  { s | W (fun i => s i) = true }

/-- **Kalmár's determinacy theorem for finite games with a computable winning function.**
Fix `m ≥ 1` and a computable `W : ℕ^m → {A, B}` (here `(Fin m → ℕ) → Bool` with
`true = A`). In the game `𝒢(m, W)` the players A and B alternately choose natural numbers,
A first, for `m` moves with perfect information, and the winner is `W` of the `m` choices.
Exactly one of the two players has a winning strategy: A having one means player I wins
(`IWins`) the Gale–Stewart game with payoff `S_W`, and B having one means player II wins
(`IIWins`) it. `S_W` is a union of cylinders of length `m`, hence open, so at least one
player wins by the Gale–Stewart theorem for open payoff sets, and at most one wins.

Sources: B. Poonen, "Undecidable problems: a sampler", in J. Kennedy (ed.),
*Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241;
read as arXiv:1204.0299v2, Section 14.1 ("Abstract games"). L. Kalmár, "Zur Theorie der
abstrakten Spiele", *Acta Scientiarum Mathematicarum (Szeged)* 4:65–85, 1928–29, cited by
the survey for determinacy (not read here). -/
theorem_wanted finiteGame_computable_xor_wins (m : ℕ) (hm : 1 ≤ m)
    (W : (Fin m → ℕ) → Bool) (hW : Computable W) :
    Xor (IWins (finiteGamePayoff m W)) (IIWins (finiteGamePayoff m W))

end MathlibExt.GameTheory.FiniteGameComputableWanted
