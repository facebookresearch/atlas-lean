# Tightness of coordinate laws on a product of Skorokhod spaces

Let $D=D[0,1]$ be the space of real càdlàg paths with the Skorokhod $J_1$ topology. For an integer $n\ge 1$, give $D^n$ the product topology and let $P_1,P_2,\ldots$ be Borel probability measures on $D^n$. For $1\le i\le n$, write $\pi_i(x)=x_i$ for the projection onto coordinate path $i$ and $P_{T,i}=P_T\circ\pi_i^{-1}$ for its [law](../../../Probability/foundations/probability-measures/probability-measure-map.md) under $P_T$.

The family $(P_T)_{T\ge 1}$ is [tight](../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md) on $D^n$ if and only if, for every $i$, the family $(P_{T,i})_{T\ge 1}$ is tight on $D$. Here tightness on a space $E$ means that for each $\varepsilon>0$ a single compact set $K\subseteq E$ has mass at least $1-\varepsilon$ under every measure in the family.

## Depends on

- [Real Skorokhod space with the $J_1$ metric](../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-with-j1-metric.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Tight family of probability measures](../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-image.md)
- [Tychonoff's theorem](../../../Topology/compactness/tychonoff-theorem.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- P. C. B. Phillips and S. N. Durlauf, [*Multiple Time Series Regression with Integrated Processes*](http://korora.econ.yale.edu/phillips/pubs/art/a043.pdf), *Review of Economic Studies* 53 (1986), 473–495, equations (5)–(6), p. 475, Appendix §1, (A1)–(A2), p. 486, and Appendix §§3–4, pp. 488–489, Lemma A.3 in the finite product setting of the proof of Theorem 2.1.
