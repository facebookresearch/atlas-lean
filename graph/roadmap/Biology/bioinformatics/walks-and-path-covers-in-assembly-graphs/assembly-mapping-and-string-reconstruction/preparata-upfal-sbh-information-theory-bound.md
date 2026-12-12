# Preparata-Upfal sequencing by hybridization at the information-theory bound

With gapped probes containing universal positions, sequencing by hybridization reconstructs random sequences whose length is proportional to the number of probes, matching the information-theoretic bound, whereas contiguous probes reach only about its square root.

Let $X$ be a uniform random sequence of length $n$ over $\{A,C,G,T\}$. A probe is a word over the alphabet extended by a universal symbol matching any base, and the response to a probe is the single bit telling whether it occurs in $X$; a probing scheme is a non-adaptive family of $M$ probes, and success means exact recovery of $X$. If a method succeeds with probability at least $c>0$, at most $2^M$ outcomes must identify a set of at least $c\,4^n$ sequences, so $n\le M/2+\tfrac12\log_2(1/c)$.

**Theorem (Preparata–Upfal, 2000).** Under the hypotheses above (the main theorem of the source), there are gapped probing schemes, with probes alternating runs of specified bases and universal positions as constructed there, and a reconstruction algorithm that recovers $X$ with probability tending to $1$ for sequence lengths

$$
n=\Theta(M),
$$

Thus the length is optimal up to a constant factor, while the full set of $4^k$ contiguous $k$-mer probes only allows lengths of order $2^k=\sqrt{M}$. The analysis of the reconstruction algorithm uses union bounds on repeated words in a random sequence as a tool.

## Depends on

None.

## Proof depends on

- [Union bound for repeated `t`-mers](../../sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/uniform-prob-has-repeated-tmer-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gapped probe design and the reconstruction algorithm.
2. Probabilistic analysis of extension ambiguities.
3. Optimality relative to the information-theoretic bound.

## Sources

- [F. P. Preparata and E. Upfal, *Sequencing-by-Hybridization at the Information-Theory Bound: An Optimal Algorithm*, Journal of Computational Biology (2000)](https://doi.org/10.1089/106652700750050970)
