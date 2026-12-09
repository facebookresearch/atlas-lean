# Definition of lopsided set disjointness

This page fixes a two-party communication problem. In it, Alice holds a small set and Bob holds a set of any size, and the two parties must decide whether the sets meet. The page also counts Alice's possible inputs.

For an integer $m \ge 1$, $[m]$ denotes the set $\{1, \dots, m\}$. So the universe $[N] \times [B]$ has $NB$ elements. $\binom{NB}{N}$ is the number of $N$-element subsets of a set of $NB$ elements.

**Definition.** For integers $N, B \ge 1$, *lopsided set disjointness* $\mathrm{LSD}_{N,B}$ (Pătraşcu, Section 1.2) gives Alice a set $S$ of exactly $N$ elements of the universe $[N] \times [B]$, Bob an arbitrary $T \subseteq [N] \times [B]$, and has value $1$ iff $S \cap T = \emptyset$; Alice has $\binom{NB}{N}$ possible inputs.

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783. Section 1.2.
