# Schwartz functions are dense in weighted $L^2(\mathbb R^n)$

Let $n\ge1$ be an integer, let $s\ge0$ be real, and let $\mu_s$ be the [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) on $\mathbb R^n$ with density $(1+|\xi|^2)^s$ with respect to Lebesgue measure. Every complex [Schwartz function](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md) $\varphi$ on $\mathbb R^n$ lies in [$L^2(\mathbb R^n,\mu_s)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), and the Schwartz functions are dense there: for every $f\in L^2(\mathbb R^n,\mu_s)$ and every $\varepsilon>0$ there is a Schwartz function $\varphi$ with $\|f-\varphi\|_{L^2(\mu_s)}<\varepsilon$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Expansion

- Prove that $\mu_s(K)<\infty$ for every [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) set $K\subseteq\mathbb R^n$ (not covered in Teschl, 2014, §7.2, p. 195).
- Prove that every smooth compactly supported function on $\mathbb R^n$ is a Schwartz function (stated without proof in Teschl, 2014, §7.1, p. 187).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, first paragraph of p. 195, after (7.20); §7.1, p. 187, (7.2) and the paragraph after it.
- Author's online copy of Teschl (2014), `schroe2.pdf`, SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917, read; the step locators follow its printed pages.
