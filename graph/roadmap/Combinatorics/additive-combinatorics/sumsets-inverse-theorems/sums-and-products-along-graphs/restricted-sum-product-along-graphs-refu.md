# Negation of Erdős Problem 808, as a statement

There are real numbers $c > 0$ and $\varepsilon > 0$ such
that for infinitely many natural numbers $n$ there are a set $A$ of $n$ positive integers and a
finite set $E$ of pairs $(a, b)$ with $a, b \in A$ and $a < b$ (the edges of a graph on $A$)
such that $|E| \ge n^{1+c}$ and
$\max(|\{a + b : (a, b) \in E\}|, |\{ab : (a, b) \in E\}|) < n^{1+c-\varepsilon}$.

Alon, Ruzsa and Solymosi constructed, for arbitrarily large $n$, sets of $n$ integers with
graphs of $n^{5/3 - o(1)}$ edges along which both the sums and the products take at most
$n^{4/3 + o(1)}$ values, and counterexamples in $\mathbb{N}$ for every $0 < c < 1$.

As of 7 December 2026, the Lean statement `restrictedSumProductAlongGraphs_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). N. Alon, I. Ruzsa and J. Solymosi, Sums, products, and
ratios along the edges of a graph, Publ. Mat. 64 (2020), 143–155, doi 10.5565/PUBLMAT6412006, write
in the abstract of their author copy (https://web.math.princeton.edu/~nalon/PDFS/sumprodrat7.pdf):
"The strongest form of their conjecture is about sums and products along the edges of a graph. In
this paper we show that this strong form of the Erdős-Szemerédi conjecture does not hold."

## Sources

- T. F. Bloom, Erdős Problems, Problem #808, https://www.erdosproblems.com/808; Noga Alon, Imre Ruzsa and József Solymosi, Sums, products and ratios along the edges of a graph, Publ. Mat. 64 (2020), 143-155, Theorem 3: for arbitrarily large m_0 there are a set A of m ≥ m_0 integers and a graph on A with Ω(m^{5/3}/log^{1/3} m) edges such that |A +_G A| + |A ·_G A| = O((m log m)^{4/3}), refuting their Conjecture 2 (the strong Erdős-Szemerédi conjecture); the construction takes A = {uw/v} for positive integers u, v, w scaled by a common denominator, so A consists of positive integers; Theorem 4 gives counterexamples A ⊂ ℕ for every 0 < c < 1, https://web.math.princeton.edu/~nalon/PDFS/sumprodrat7.pdf.
