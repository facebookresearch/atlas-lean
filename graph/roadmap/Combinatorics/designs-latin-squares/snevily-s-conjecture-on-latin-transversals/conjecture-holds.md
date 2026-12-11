# Snevily's conjecture, as a statement

Let $G$ be a finite abelian group of odd order, written
additively, and let $A, B \subseteq G$ be subsets with $|A| = |B|$. Then there is a bijection
$f \colon A \to B$ such that the sums $a + f(a)$, for $a \in A$, are pairwise distinct.

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
B. Arsovski, “A proof of Snevily’s conjecture”, Israel J. Math. 182(1) (2011), 505–508,
doi:10.1007/s11856-011-0040-6, writes (abstract): “We prove Snevily’s conjecture, which states that
for any positive integer $k$ and any two $k$-element subsets $\{a_1, \ldots, a_k\}$ and
$\{b_1, \ldots, b_k\}$ of a finite abelian group of odd order there exists a permutation
$\pi \in S_k$ such that all sums $a_i + b_{\pi(i)}$ ($i \in [1, k]$) are pairwise distinct.”

## Sources

- Boris Arsovski, A proof of Snevily's conjecture, Israel J. Math. 182 (2011), 505-508.
