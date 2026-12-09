# No infinite critical bond or site cluster on the cubic lattice

On $\mathbb Z^3$, each unoriented nearest-neighbor edge is indexed once by $(x,i)$ for the step from $x$ to $x+e_i$. In bond percolation these edges are independently open with probability $p$ and the cluster at $x$ is the set reachable by finite open paths, including $x$. In site percolation the vertices are independently open with probability $p$ and two nearest neighbors are linked only when both are open; the cluster at a closed vertex is empty. For a model, its critical probability is the infimum over $p\in[0,1]$ with positive probability of an infinite origin cluster, the infimum of the empty set being $0$. Each model uses its own threshold.

At the bond threshold, almost surely every bond cluster is finite. At the site threshold, almost surely every site cluster is finite.

**Conventions.** Use the nearest-neighbor lattice and the two product Bernoulli laws. A real parameter passed to either Bernoulli law is clamped to $[0,1]$.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Proof depends on

None.

## Remarks

**The source's version.** Accompanying manuscript, Theorem 1.1: "For nearest-neighbor Bernoulli bond percolation on $\mathbb Z^3$, there is almost surely no infinite open cluster at the bond critical parameter. The same assertion holds for nearest-neighbor Bernoulli site percolation at the site critical parameter."

## Expansion

A good expansion links pages for the steps of the manuscript's proof, which, in its words, "establishes critical extinction for both models without using an external criticality theorem" (Section 1): the finite connection comparison of Section 2 (Proposition 2.1), the planar boundaries and finite scales of Section 3, the extension of a connection through a fresh region of Section 4, the relay between neighboring cubes of Section 5, and the adaptive exploration and final contradiction of Section 6.

## Sources

- Proved in the openai/math formal development ([OAI.CriticalZ3.critical_no_infinite](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Main.lean), commit fd4aeeb2), checked with Comparator v4.34.0 against the challenge statement lean/ComparatorChallenges/CriticalZ3.lean, permitting only the axioms propext, Quot.sound and Classical.choice; certificate record (run of 2026-10-10): [https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json)
- [Pinned source statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CriticalZ3.lean#L56-L60)
- [Scope of the source formalization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/213.md)
- [Accompanying manuscript: Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf), Theorem 1.1 and Sections 1–6. The source is a preprint; no published version is listed.
