# Effective boundary for nearest neighbor voting

In the metric binary setting of nearest neighbor voting, take $0\le p\le1$ and $\Delta\ge0$. Use closed balls $B(x,r)$, the support $S$ of $\mu$ and positive-mass averages $\eta(B(x,r))$ as in the definition of smoothness, without assuming smoothness. The probability radius at $x\in\mathcal X$ is

$$
r_p(x)=\inf\{r\ge0:\mu(B(x,r))\ge p\}.
$$

The infimum is taken in $[0,\infty]$, so an empty set of radii gives $+\infty$. For each $x\in S$, test every finite radius $0\le r\le r_p(x)$ for which $\mu(B(x,r))>0$. This includes $r=0$ at an atom, where the average is $\eta(x)$.

- The positive interior $\mathcal X^+_{p,\Delta}$ consists of the points $x\in S$ with $\eta(x)>1/2$ and $\eta(B(x,r))\ge1/2+\Delta$ at every tested radius.
- The negative interior $\mathcal X^-_{p,\Delta}$ consists of the points $x\in S$ with $\eta(x)<1/2$ and $\eta(B(x,r))\le1/2-\Delta$ at every tested radius.

The effective boundary is

$$
\partial_{p,\Delta}=\mathcal X\setminus(\mathcal X^+_{p,\Delta}\cup\mathcal X^-_{p,\Delta}).
$$

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Regression smoothness in the mass of a ball](regression-smoothness-in-ball-mass.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2.2, (3), p. 5, and §2.3, p. 7; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §B, Lemma 14, p. 13, and §C.2, Lemma 18, p. 15.
