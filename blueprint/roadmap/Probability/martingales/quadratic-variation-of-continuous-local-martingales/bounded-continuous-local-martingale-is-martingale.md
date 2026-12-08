# A uniformly bounded continuous local martingale is a martingale

Let $M$ be a continuous local martingale in the full stopped-process convention on a probability space with a right-continuous filtration. If some finite deterministic $K$ bounds $|M_t|$ for every $t\ge0$ on a common full-probability event, then $M$ is a martingale in that filtration. The start need not be zero.

## Depends on

- [Local martingales in the stopped-process convention](local-martingale.md)

## Proof depends on

Dominated convergence for the stopped conditional-expectation identities.

## Proof sketch

Each $M_t$ is integrable by the bound. For $s\le t$ and a localizing sequence $(T_n)$, use $\mathbb E[M_{t\wedge T_n}\mid\mathcal F_s]=M_{s\wedge T_n}$. For each fixed $s,t$, the stopped values eventually equal the original values almost surely, and their absolute values are bounded by $K$. Conditional dominated convergence gives the unstopped martingale identity. Equivalently, integrate the stopped identity over each event in $\mathcal F_s$ and use ordinary dominated convergence on both sides.

## Sources

- P. S. Dey, [MATH 562, Lecture 11: Local Martingale](https://psdey.web.illinois.edu/MATH562FA23/lec11.pdf), University of Illinois, Fall 2023, §11.1, Proposition 11.2(ii) (p. 11–1), for the dominated-convergence argument in the continuous zero-start setting. The same argument here uses only the full stopped-process martingale identities, which include $M_0$.
- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si2.pdf), May 11, 2007, §4, Proposition 4.7(i) (p. 24), gives the class DL result under the usual conditions and the convention used there.
