# The multicolored sunflower conjecture of Alon, Shpilka and Umans, as a statement

There are a real number $\varepsilon > 0$ and a
natural number $n_0$ such that for every $n > n_0$, every finite set $S$ of triples $(x, y, z)$ of
vectors in $(\mathbb{Z}/3)^n$ with $x + y + z = 0$ for every $(x, y, z) \in S$ and with
$|S| \ge 3^{(1 - \varepsilon) n}$ contains a multicolored sunflower: triples
$(x_1, y_1, z_1), (x_2, y_2, z_2), (x_3, y_3, z_3) \in S$, not all three equal, with
$x_1 + y_2 + z_3 = 0$.

As of 7 December 2026, the Lean statement `multicoloredSunflowerConjecture_holds` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- C. Umans, in Complexity Theory, Oberwolfach Reports 9 (2012), no. 54, p. 3292, Conjecture 7, DOI 10.4171/OWR/2012/54; J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and C. Umans, On cap sets and the group-theoretic approach to matrix multiplication, Discrete Anal. 2017:3, arXiv:1605.06702, Theorem A′: for H ≅ (ℤ/q)ⁿ, q a prime power, every tricolored sum-free set in H (Definition 3.1) has at most 3 |H|^{1 - δ/log q} elements, δ = 0.0566...; Section 1: Alon, Shpilka and Umans showed that a tricolored version of the cap set bounds would disprove the strong USP conjecture (the source's Theorem 8), and Theorem A disproves it via their result; Kleinberg, Sawin and Speyer, arXiv:1607.00047, abstract, restate the bound as 3 θⁿ, θ ≈ 2.755, https://arxiv.org/abs/1605.06702.
