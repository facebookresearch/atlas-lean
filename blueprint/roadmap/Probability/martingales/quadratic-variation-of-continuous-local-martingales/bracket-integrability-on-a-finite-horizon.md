# Integrability of the bracket on a finite horizon

Let $M$ be a real continuous local martingale with $M_0=0$ for a filtration satisfying the usual conditions, and let $A=\langle M\rangle$ be its bracket obtained by pasting the brackets of its bounded stops. Fix a deterministic $T<\infty$, $T\ge0$. Then $\mathbb E[A_T]<\infty$ if and only if $M$ is a true martingale on $[0,T]$ with $\sup_{0\le t\le T}\mathbb E[M_t^2]<\infty$. In that case $M^2-A$ is a true martingale on $[0,T]$ and $\mathbb E[M_t^2]=\mathbb E[A_t]$ for every $0\le t\le T$.

## Proof

For the exit times $\tau_n=\inf\{s\ge0:|M_s|\ge n\}$, the stopped compensated square is a martingale starting at zero. In particular,

$$
\mathbb E[M_{t\wedge\tau_n}^2]=\mathbb E[A_{t\wedge\tau_n}].
$$

If $A_T$ is integrable, the right side is bounded by $\mathbb E[A_T]$ for every $n$ and $t\le T$. At each fixed $t$, the stopped values of $M$ are therefore uniformly integrable and converge almost surely, hence in $L^1$, to $M_t$. Passing to the limit in their martingale identities gives the true martingale property. Fatou's lemma gives $\mathbb E[M_t^2]\le\mathbb E[A_T]$ uniformly on $[0,T]$.

Conversely, if $M$ is an $L^2$-bounded martingale on $[0,T]$, Doob's inequality makes $\sup_{s\le T}M_s^2$ integrable. In the displayed identity use dominated convergence on the left and monotone convergence on the right. This gives the expectation identity, in particular $\mathbb E[A_T]<\infty$. Now $\sup_{s\le T}M_s^2+A_T$ dominates the absolute values of the stopped compensated squares, so their martingale identities also pass to the limit.

## Remarks

For a standard Brownian motion $B$, $B_t^2-t$ is a martingale and $\langle B\rangle_t=t$. Thus the criterion holds on each finite horizon, not uniformly over $[0,\infty)$.

The local conclusion alone does not imply integrability of the compensated square. Let $Z$ be finite almost surely, independent of $B$, with $\mathbb E[Z^2]=\infty$, and use the usual augmentation of the Brownian filtration enlarged by $Z$ at time zero. The process $M_t=ZB_t$ is the local Brownian integral with constant-in-time integrand $Z$, so $A_t=Z^2t$. For $t>0$, $0<\mathbb E|B_t^2-t|<\infty$; independence gives $\mathbb E|M_t^2-A_t|=\mathbb E[Z^2]\,\mathbb E|B_t^2-t|=\infty$. It is this failure of absolute integrability, not subtraction of two infinite expectations, that rules out a true martingale.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [Pasting bounded brackets at exit times](pasting-bounded-brackets-at-exit-times.md)

## Proof depends on

- [Doob's $L^2$ maximal inequality for right-continuous martingales](../stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [Uniform integrability and convergence in $L^1$](../../../MeasureTheory/integration/scheff-s-lemma/uniform-integrable-tfae-of-tendsto-in-me.md)

## Sources

- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), November 1, 2019, §6.3, Theorem 6.20 and Corollary 6.25 (finite-horizon equivalence, compensated square, and expectation identity); the Brownian example following Corollary 6.25 and Theorem 6.26 (bracket of the Brownian integral used in the example).
