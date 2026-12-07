# LSD reduces to blocked LSD

This page asks how much harder lopsided set disjointness is than its blocked form, where Alice's set has exactly one element in each block. The question matters because the blocked form is easier to use in reductions to data-structure problems.

For an integer $m \ge 1$, $[m]$ denotes the set $\{1, \dots, m\}$. For integers $N, B \ge 1$, the problem $\mathrm{LSD}_{N,B}$ (lopsided set disjointness) works as follows. Alice gets a set $S$ of exactly $N$ elements of the universe $[N] \times [B]$. Bob gets an arbitrary $T \subseteq [N] \times [B]$. The value is $1$ iff $S \cap T = \emptyset$.

Its restriction *blocked* $\mathrm{LSD}$ splits the universe into the $N$ blocks $\{i\} \times [B]$. It also promises that $S$ contains exactly one element of every block.

In the statement below, a reduction with $O(N)$ additional communication works in two steps. First, Alice and Bob exchange at most $cN$ bits, for a constant $c$. Then they turn their inputs into an instance of blocked $\mathrm{LSD}$ that has the same value. A protocol for blocked $\mathrm{LSD}$ then solves that instance.

**Theorem.** General $\mathrm{LSD}_{N,B}$ reduces to blocked $\mathrm{LSD}$ with $O(N)$ additional communication (Pătraşcu, Lemma 9).

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783. Section 3, Lemma 9.
