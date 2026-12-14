/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.SearchProblems

/-!
# Zero-error probabilistic search with an oracle

`FZPPWithOracle O` is the class of search problems solved by a zero-error probabilistic
polynomial-time oracle machine with oracle `O`: on every input and every choice of random bits the
machine outputs either a solution or the failure symbol `⊥`, and on every input that has a solution
it outputs a solution for at least half of the random strings. `FZPPWithNPOracle`, the class
`FZPP^NP`, allows any oracle in `NP`.

The oracle machine is the one of `Cslib.Complexity.Classes.PWithOracle` and
`Cslib.Complexity.Classes.NPWithOracle` (`Cslib.Complexity.Classes.evalOracle`), run on the
encoding of the pair of the input and the random string, as `NPWithOracle` runs it on the pair of
the input and the witness; random strings are counted as in `Cslib.Complexity.Classes.RP`.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
  Polynomial Hierarchy* (Section 1, p. 44:3, and Theorem 7, p. 44:9)][kleinberg2021total]
* [S. Ghentiyala, Z. Li and N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP*
  (Section 1.1, p. 4)][ghentiyala2025range]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SearchProblemsWanted

open MetaMathlibExt MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

/-- **Zero-error probabilistic polynomial-time search with an oracle.** For a Boolean oracle `O`
on bitstrings, a search relation `R` is in `FZPP^O` when there are polynomials `p` and `q` and
polynomial-time functions `nextQ` and `final`, the latter answering a bitstring or the failure
symbol `⊥` (`none`), such that the following oracle machine works on every input `x`. For a random
string `ρ` of length `p(|x|)`, the machine runs on the encoding of the pair `(x, ρ)`: starting from
the empty history `h`, it makes `p(|x|)` rounds, each computing the query `y = nextQ(·, h)` and,
when `|y| ≤ q(|x|)`, appending `(y, O(y))` to `h` (otherwise skipping the remaining rounds), and it
outputs `final(·, h)`. Every output `some y` is a solution, `R x y`; and when `x` has a solution,
at least half of the `2^{p(|x|)}` random strings give an output `some y`.

Both sources' algorithms are zero-error. Kleinberg, Korten, Mitropolsky and Papadimitriou make
`⌈n/α⌉` independent trials and fail with probability below `e^{-n}`, which is this form.
Ghentiyala, Li and Stephens-Davidowitz repeat trials until one succeeds, in expected polynomial
time; stopping after polynomially many steps and answering `⊥` turns that into this form with
failure probability at most `1/2`, by Markov's inequality. The class is the reading of
"functional ZPP" here.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (Section 1, p. 44:3, "functional ZPP (Monte Carlo algorithms) with a
satisfiability oracle", and Theorem 7, p. 44:9, "FZPP denotes functional ZPP")][kleinberg2021total];
[S. Ghentiyala, Z. Li and N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP*
(Section 1.1, p. 4, "a zero-error randomized algorithm with access to an NP
oracle")][ghentiyala2025range]; the class is the reading of functional ZPP here. -/
def FZPPWithOracle (O : List Bool → Bool) : Set SearchRel :=
  {R | ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Option (List Bool),
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ x : List Bool,
      (∀ ρ : Fin (p.eval x.length) → Bool, ∀ y : List Bool,
        evalOracle (q.eval x.length) nextQ final O
          (BitstringEncoding.bitEncode (x, List.ofFn ρ)) (p.eval x.length) [] = some y →
          R x y = true) ∧
      ((∃ y : List Bool, R x y = true) →
        2 ^ (p.eval x.length) ≤ 2 * Set.ncard {ρ : Fin (p.eval x.length) → Bool |
          (evalOracle (q.eval x.length) nextQ final O
            (BitstringEncoding.bitEncode (x, List.ofFn ρ)) (p.eval x.length) []).isSome})}

/-- **The class `FZPP^NP`.** A search relation is in `FZPP^NP` when it is in `FZPP^O` for some
oracle `O` in `NP`.

The source's oracle is satisfiability; every language in `NP` reduces to it in polynomial time, so
an oracle in `NP` and a satisfiability oracle give the same class.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (Section 1, p. 44:3, and Theorem 7, p. 44:9)][kleinberg2021total];
[S. Ghentiyala, Z. Li and N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP*
(Section 1.1, p. 4, "with access to an NP oracle")][ghentiyala2025range]. -/
def FZPPWithNPOracle : Set SearchRel :=
  {R | ∃ O ∈ NP, R ∈ FZPPWithOracle O}

end Cslib.SearchProblemsWanted
