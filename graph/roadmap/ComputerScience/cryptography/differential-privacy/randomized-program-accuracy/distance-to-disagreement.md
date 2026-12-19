# Distance to disagreement

Let $f:\mathcal U\to\mathcal V$ be a function and let $d:\mathcal U\times\mathcal U\to\mathbb R\cup\{+\infty\}$ satisfy $d(u,u')=d(u',u)\ge 0$ and $d(u,u)=0$. No triangle inequality or separation of distinct inputs is required. The *distance to disagreement* at $u\in\mathcal U$ is the [infimum](../../../../Order/lattices-boolean-algebras/complete-lattice.md)

$$
\mathrm{dd}_{f,d}(u)=\inf\{d(u,u'):u'\in\mathcal U,\ f(u')\ne f(u)\}.
$$

The infimum is taken in $[0,+\infty]$, with empty infimum $+\infty$. For a randomized program $P$ measured against its deterministic ideal $f=\det(P)$, the authors write this distance as $\mathrm{dd}(P,u)$.

## Depends on

- [Infima in a complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattice.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §2, distance conventions and Definition 1; Appendix C, Definition 12 ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
