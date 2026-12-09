# No infinite critical bond or site cluster on the cubic lattice, as a statement

On $\mathbb Z^3$, each unoriented nearest-neighbor edge is indexed once by $(x,i)$ for the step from $x$ to $x+e_i$. In bond percolation these edges are independently open with probability $p$ and the cluster at $x$ is the set reachable by finite open paths, including $x$. In site percolation the vertices are independently open with probability $p$ and two nearest neighbors are linked only when both are open; the cluster at a closed vertex is empty. For a model, its critical probability is the infimum over $p\in[0,1]$ with positive probability of an infinite origin cluster, the infimum of the empty set being $0$. Each model uses its own threshold.

This is the statement that, at the bond threshold, almost surely every bond cluster is finite. At the site threshold, almost surely every site cluster is finite.

Duminil-Copin (2019) writes that the statement that $\theta(p_c)=0$ on $\mathbb Z^d$ for every $d\ge3$ (his Conjecture 1) "is widely considered as the major open question in the field", and that "the conjecture still resists and basically no improvement has been obtained" (Proc. ICM 2018, Section 1.2). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Critical bond and site percolation on the cubic lattice" (OpenAI Math Release preprint OAI:Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026, September 24, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** Use the nearest-neighbor lattice and the two product Bernoulli laws. A real parameter passed to either Bernoulli law is clamped to $[0,1]$.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Remarks

**The source's version.** Accompanying manuscript, Theorem 1.1: "For nearest-neighbor Bernoulli bond percolation on $\mathbb Z^3$, there is almost surely no infinite open cluster at the bond critical parameter. The same assertion holds for nearest-neighbor Bernoulli site percolation at the site critical parameter."

## Expansion

A good expansion links pages for the steps of the manuscript's proof, which, in its words, "establishes critical extinction for both models without using an external criticality theorem" (Section 1): the finite connection comparison of Section 2 (Proposition 2.1), the planar boundaries and finite scales of Section 3, the extension of a connection through a fresh region of Section 4, the relay between neighboring cubes of Section 5, and the adaptive exploration and final contradiction of Section 6.

## Sources

- [Comparator statement: `OAI.CriticalZ3.critical_no_infinite`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CriticalZ3.lean#L56-L59), in the formal development in the openai/math repository at commit fd4aeeb2 (solution: [OAI.CriticalZ3.critical_no_infinite](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Main.lean)), with the challenge permitting only the axioms propext, Quot.sound and Classical.choice. An external certificate record reports a Comparator v4.34.0 check of this development (run of 2026-10-10): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- [Formalization scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/213.md)
- H. Duminil-Copin, "Sixty years of percolation", *Proceedings of the International Congress of Mathematicians (ICM 2018)* (2019), 2829–2856, <https://doi.org/10.1142/9789813272880_0162>: Sections 1.2 and 1.3.1, Conjectures 1 and 2; read in [arXiv:1712.04651v1](https://arxiv.org/abs/1712.04651v1).
- OpenAI, "Critical bond and site percolation on the cubic lattice", OpenAI Math Release preprint OAI:Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026, September 24, 2026, Theorem 1.1 and Sections 1–6, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf>. The source is a preprint; no published version is listed.
