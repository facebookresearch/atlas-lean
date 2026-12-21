# A continuous process with no uniformly close martingale

Let $W$ be a real [Brownian motion](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-unbounded-at-top.md) with $W_0 = 0$, let $\tau = \inf\{u \ge 0 : W_u = 1\}$, and let $T = \pi/2$. Then $\tau < \infty$ almost surely, so the process

$$S_t = W_{(\tan t) \wedge \tau}, \quad t \in [0, \pi/2), \qquad S_{\pi/2} = 1,$$

has continuous paths almost surely. For any filtration to which $S$ is adapted, such as its natural filtration, there are no probability $Q$ equivalent to $P$ and $Q$-martingale $M$ with $|S_t - M_t| < 1/3$ almost surely for every $t \in [0, T]$.

## Depends on

- [Brownian motion is unbounded above and below at infinity](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-unbounded-at-top.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Brownian motion is unbounded above and below at infinity](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-unbounded-at-top.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof

Almost surely $W$ exceeds $1$ at some time and starts at $0$, so by continuity it hits $1$, and $\tau < \infty$. Then $(\tan t) \wedge \tau = \tau$ for $t$ close to $\pi/2$, so $S_t = W_\tau = 1$ near $\pi/2$ and $S$ is continuous on $[0, \pi/2]$. Suppose $Q \sim P$ and $M$ is a $Q$-martingale with $|S_t - M_t| < 1/3$ almost surely for all $t$. At $t = T$, $M_T > S_T - 1/3 = 2/3$ almost surely. Then $M_0 = E_Q[M_T \mid \mathcal F_0] > 2/3$ almost surely: on the $\mathcal F_0$-measurable set $A = \{E_Q[M_T \mid \mathcal F_0] \le 2/3\}$,

$$E_Q[(M_T - 2/3) 1_A] = E_Q[(E_Q[M_T \mid \mathcal F_0] - 2/3) 1_A] \le 0$$

with $M_T - 2/3 > 0$, so $Q(A) = 0$, and $P(A) = 0$ since $P \sim Q$. But $S_0 = W_0 = 0$, so $|S_0 - M_0| < 1/3$ forces $M_0 < 1/3$, a contradiction.

The source uses this example to show that its condition of retirement with positive conditional probability cannot be dropped: the process satisfies the weaker assumption of Levental and Skorohod (1997), being a martingale on $[0, \pi/2)$, but not the conclusion of the theorem on uniformly close martingales. That comparison is not stated on this page.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Remark 2.12.
