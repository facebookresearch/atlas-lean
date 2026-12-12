/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Combinatorics.BinaryChvatalSankoff
public import MathlibExt.Probability.EfronStein

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

noncomputable section

/-- **Linear variance upper bound for binary LCS.** Let $n \in \mathbb{N}$ with $n \ge 1$,
and choose $X$ and $Y$ independently and uniformly from $\{0,1\}^n$. If
$L_n = \mathrm{LCS}(X,Y)$ is the length of a longest common subsequence, then
$\mathrm{Var}(L_n) \le n/2$.

Here $\mu_n = \mathbb{E}[L_n]$ is `expectedLCSLength n`, and the population variance is
$4^{-n} \sum_{(x,y) \in (\{0,1\}^n)^2} (\mathrm{LCS}(x,y) - \mu_n)^2$.
Uniform averaging over all ordered binary-string pairs encodes independence and uniformity.

Sources: J. Michael Steele, "An Efron–Stein Inequality for Nonsymmetric Statistics",
The Annals of Statistics (1986),
https://repository.upenn.edu/entities/publication/19ff7ab0-0ee2-47a7-9ea2-b499cd921ae2;
Christian Houdré and Ümit Işlak, "A Central Limit Theorem for the Length of the Longest Common
Subsequences in Random Words", Electron. J. Probab. 28 (2023), 1–24,
https://doi.org/10.1214/22-EJP894, author copy https://arxiv.org/abs/1408.1559v6,
§1, equation (1.4), specialized to $p_1 = p_2 = 1/2$. -/
theorem_wanted linearVarianceUpperBound_wanted (n : ℕ) (hn : 1 ≤ n) :
    (∑ pair ∈ uniformBinaryStringPairs n,
        ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength n) ^ 2) /
      (Fintype.card (BinaryStringPair n) : ℝ) ≤ (n : ℝ) / 2

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
