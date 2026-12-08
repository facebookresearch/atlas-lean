# Negation of de Caen's conjecture on Turán densities

It is not the case that $k \, (1 - \pi(K_{k+1}^{(k)}))$
tends to $\infty$ as $k \to \infty$, where $\pi(K_{k+1}^{(k)})$ is the Turán density of the
complete $k$-uniform hypergraph $K_{k+1}^{(k)}$ on $k+1$ vertices.

As of 8 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit 8fa1788d0d1a5673304e9b51348c29b91c2a435a). The published proof is O. Pikhurko, Constructions of Turán systems that are tight up to a multiplicative constant, Adv. Math. 464 (2025), 110148, doi 10.1016/j.aim.2025.110148, Section 1 and Theorem 1.1.

## Remarks

**The source's claims beyond the statement above.** AimPL, Hypergraph Turán problem, Section 1 (Complete hypergraphs), Problem 1.3 (the second so labelled, after de Caen's 500-dollar offer): "Does $k(1-\pi(K_{k+1}^k))$ tend to $\infty$ as $k\to\infty$?"

Pikhurko, arXiv:2406.07443v2 (published in Advances in Mathematics 464 (2025) 110148), Abstract: "For positive integers $n\geqslant s>r$, the *Turán function* $T(n,s,r)$ is the smallest size of an $r$-graph with $n$ vertices such that every set of $s$ vertices contains at least one edge. Also, define the *Turán density* $t(s,r)$ as the limit of $T(n,s,r)/{n\choose r}$ as $n\to\infty$."

Pikhurko, arXiv:2406.07443v2 (published in Advances in Mathematics 464 (2025) 110148), Section 1: "De Caen [dC94, Page 190] conjectured that $r\cdot t(r+1,r)\to\infty$ as $r\to\infty$ and offered 500 Canadian dollars for proving or disproving this."

Pikhurko, arXiv:2406.07443v2 (published in Advances in Mathematics 464 (2025) 110148), Section 1, before Theorem 1.1: "Here we disprove de Caen’s conjecture (and thus confirm the intuition of Frankl and Rödl), with the following explicit constants."

Pikhurko, arXiv:2406.07443v2 (published in Advances in Mathematics 464 (2025) 110148), Theorem 1.1: "For all integers $n>r\geqslant 1$, it holds that $T(n,r+1,r)\leqslant\frac{6.239}{r+1}\,{n\choose r}$."

## Sources

- AimPL, Hypergraph Turán problem, Section 1 (Complete hypergraphs), Problem 1.3 (the second item so labelled), http://aimpl.org/hypergraphturan/1/.
- D. de Caen, The current status of Turán's problem on hypergraphs, in Extremal problems for finite sets (Visegrád, 1991), Bolyai Society Mathematical Studies 3, János Bolyai Mathematical Society, Budapest, 1994, 187–197, page 190. Its text could not be opened; the page locator is the one Pikhurko gives.
- O. Pikhurko, Constructions of Turán systems that are tight up to a multiplicative constant, Advances in Mathematics 464 (2025), 110148, https://doi.org/10.1016/j.aim.2025.110148, https://pikhurko.github.io/E/Pikhurko25am.pdf; preprint arXiv:2406.07443v2, https://arxiv.org/abs/2406.07443v2, Abstract, Section 1 and Theorem 1.1. Locators are those of arXiv:2406.07443v2.
