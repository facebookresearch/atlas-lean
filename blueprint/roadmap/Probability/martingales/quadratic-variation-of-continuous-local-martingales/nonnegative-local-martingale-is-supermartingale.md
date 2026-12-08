# A nonnegative local martingale is a supermartingale

Let $M$ be a real local martingale in the full stopped-process convention on a probability space with a right-continuous filtration. Suppose $M_t\ge0$ for every $t\ge0$ on a common full-probability event. Then $M_t$ is integrable for every $t$, and $\mathbb E[M_t\mid\mathcal F_s]\le M_s$ almost surely for $s\le t$. Thus $M$ is a supermartingale. Right-continuous paths suffice; path continuity is not required.

## Depends on

- [Local martingales in the stopped-process convention](local-martingale.md)

## Proof depends on

Ordinary and conditional Fatou inequalities for the nonnegative stopped values.

## Proof sketch

With a localizing sequence $(T_n)$, the true stopped martingales have $\mathbb E M_{t\wedge T_n}=\mathbb E M_0<\infty$. The stopped values converge almost surely to $M_t$, so ordinary Fatou gives $\mathbb E M_t\le\mathbb E M_0$ and hence integrability. Conditional Fatou then gives

$$
\mathbb E[M_t\mid\mathcal F_s]\le\liminf_n\mathbb E[M_{t\wedge T_n}\mid\mathcal F_s]=\liminf_n M_{s\wedge T_n}=M_s
$$

almost surely. The full stopped-process convention supplies integrability of the start, not a claim about a nonintegrable initial value under a different convention.

## Expansion

Link the conditional Fatou inequality for nonnegative random variables and keep the unconditional integrability step before using the resulting conditional expectations.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si2.pdf), May 11, 2007, §4, Proposition 4.7(ii) (p. 24), states the right-continuous nonnegative result under the usual conditions and the local-martingale convention used there.
- P. S. Dey, [MATH 562, Lecture 11: Local Martingale](https://psdey.web.illinois.edu/MATH562FA23/lec11.pdf), University of Illinois, Fall 2023, §11.1, Proposition 11.2(i) (p. 11–1), uses conditional Fatou in the continuous setting and assumes integrability at every time. In the full stopped-process convention above, the separate ordinary Fatou argument establishes that assumption rather than silently importing it.
