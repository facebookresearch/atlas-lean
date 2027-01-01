# Convergence to multivariate Wiener measure

Let $D=D[0,1]$ be the real Skorokhod space with the $J_1$ topology, and give $D^n$ the product topology for an integer $n\ge 1$. Let $P_T$, $T=1,2,\ldots$, be Borel probability measures on $D^n$. Write $\mathcal W_n$ for the law on this space of an [$n$-dimensional standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at zero and restricted to $[0,1]$.

Suppose that:

- For each $i=1,\ldots,n$, the laws under $P_T$ of the coordinate path $x_i$ form a tight family on $D$.
- For every integer $k\ge 1$ and $0\le r_1<\cdots<r_k\le 1$, the joint law under $P_T$ of

    $$
    \bigl(x(r_1),\ldots,x(r_k)\bigr)\in (\mathbb R^n)^k,
    \qquad x(r)=\bigl(x_1(r),\ldots,x_n(r)\bigr),
    $$

    converges weakly as $T\to\infty$ to its law under $\mathcal W_n$.

Then $P_T$ converges weakly to $\mathcal W_n$ on $D^n$.

## Depends on

- [Skorokhod space and evaluation maps](../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Tight family of probability measures](../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)
- [$d$-dimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Tightness of coordinate laws on a product of Skorokhod spaces](tightness-of-coordinate-laws-on-a-product-of-skorokhod-spaces.md)
- [Weak convergence in the real Skorokhod space via tightness and finite-dimensional convergence](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/prokhorov-tightness-bridge-c-and-d.md)
- [The Skorokhod space is Polish](../../../Probability/convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Probability measures on a separable metrizable space form a separable metrizable space](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-metrizable-space.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [The evaluations generate the Borel sigma-algebra on the Skorokhod space](../../../Probability/convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- P. C. B. Phillips and S. N. Durlauf, [*Multiple Time Series Regression with Integrated Processes*](http://korora.econ.yale.edu/phillips/pubs/art/a043.pdf), *Review of Economic Studies* 53 (1986), 473–495, equations (5)–(6) and the description of the Brownian limit, pp. 475–476; Appendix §§1–2, (A1)–(A2), (A4) and Lemma A.1, pp. 486–487; Appendix §3, the convergence criterion on p. 488 and Lemma A.3 on p. 489; §4, proof of Theorem 2.1, p. 489, for the criterion in terms of the coordinate laws.
