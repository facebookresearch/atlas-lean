# Blocked lopsided set disjointness

This page fixes a restricted form of lopsided set disjointness. In this form, Alice's set has a fixed shape with respect to a split of the universe into blocks. The page also counts the possible inputs of each party in this form.

For an integer $m \ge 1$, $[m]$ denotes the set $\{1, \dots, m\}$. For integers $N, B \ge 1$, the problem $\mathrm{LSD}_{N,B}$ (lopsided set disjointness) works as follows. Alice gets a set $S$ of exactly $N$ elements of the universe $[N] \times [B]$. Bob gets an arbitrary $T \subseteq [N] \times [B]$. The value is $1$ iff $S \cap T = \emptyset$.

**Definition.** For $\mathrm{LSD}_{N,B}$ as above, its restriction *blocked* $\mathrm{LSD}_{N,B}$ (Pătraşcu, Section 3) splits the universe into the $N$ blocks $\{i\} \times [B]$ and promises that $S$ contains exactly one element of every block, so Alice has $B^N$ possible inputs ($N \log_2 B$ bits) while Bob still has $2^{NB}$ ($NB$ bits).

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783. Section 3 (definition of Blocked-LSD).
