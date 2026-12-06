# Bounded optional sampling for right-continuous martingales

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and let $M=(M_t)_{t\ge0}$ be a real martingale with right-continuous paths. If $\sigma\le\tau\le T$ are stopping times bounded by a finite constant $T$, then $M_\sigma$ and $M_\tau$ are integrable, and

$$M_\sigma=\mathbb E[M_\tau\mid\mathcal F_\sigma]\quad\text{almost surely},\qquad \mathbb E M_\sigma=\mathbb E M_\tau=\mathbb E M_0.$$

Here $\mathcal F_\theta=\{A\in\mathcal F:A\cap\{\theta\le t\}\in\mathcal F_t\text{ for every }t\ge0\}$ is the stopped sigma-algebra. The filtration need not be complete or right-continuous, and the paths need not be continuous.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)

## Proof depends on

- [Dyadic upper approximations of bounded stopping times](dyadic-upper-approximations-of-bounded-stopping-times.md)

## Proof

First, for any stopping time $\theta\le T$ and deterministic $t\ge0$, $\theta\wedge t$ is $\mathcal F_t$-measurable. Round it up on the dyadic grid and cap the rounded value at $t$. The resulting times are $\mathcal F_t$-measurable, take finitely many values in $[0,t]$, and decrease to $\theta\wedge t$. Adaptedness gives $\mathcal F_t$-measurability of $M$ at each such rounded time. Right-continuity then gives $\mathcal F_t$-measurability of $M_{\theta\wedge t}$. For any Borel set $B\subseteq\mathbb R$,

$$\{M_\theta\in B\}\cap\{\theta\le t\}=\{M_{\theta\wedge t}\in B\}\cap\{\theta\le t\}\in\mathcal F_t.$$

Taking $t=T$ also proves ambient measurability, so $M_\theta$ is $\mathcal F_\theta$-measurable.

Put $C=T+1$. If a stopping time $\eta\le C$ has finitely many values $t_1<\cdots<t_m$, then $M_\eta=\mathbb E[M_C\mid\mathcal F_\eta]$ almost surely. Indeed, for $A\in\mathcal F_\eta$, each $A\cap\{\eta=t_i\}$ belongs to $\mathcal F_{t_i}$ by taking the difference of two successive level events (or just the first level event when $i=1$). Test the deterministic martingale identity $M_{t_i}=\mathbb E[M_C\mid\mathcal F_{t_i}]$ on these sets and sum. The finite-valued stopped variable is integrable since it is a finite sum of restrictions of integrable variables.

Apply this identity to the dyadic upper approximations $\theta_k$ of $\theta=\sigma$ and $\theta=\tau$. The conditional expectations of one fixed integrable variable $M_C$ over arbitrary sub-sigma-algebras are uniformly integrable. To see this, put $Y=\mathbb E[X\mid\mathcal G]$ for $X=M_C$; for $K,R>0$,

$$\mathbb E[|Y|\mathbf 1_{\{|Y|>R\}}]\le \mathbb E[|X|\mathbf 1_{\{|X|>K\}}]+K\frac{\mathbb E|X|}{R}.$$

This follows by conditional Jensen's inequality, truncating $|X|$, and Markov's inequality. First let $R$ tend to infinity with $K$ fixed, then let $K$ tend to infinity to obtain the uniform tail bound. Right-continuity and $\theta_k\downarrow\theta$ now give both pointwise convergence and, by uniform integrability, convergence in $L^1$ to $M_\theta$.

If $\alpha\le\beta$ are stopping times, then $\mathcal F_\alpha\subseteq\mathcal F_\beta$: intersect $A\cap\{\alpha\le t\}$ with $\{\beta\le t\}$. Thus for $A\in\mathcal F_\sigma$ we have $A\in\mathcal F_{\sigma_k}\cap\mathcal F_{\tau_k}$, and both $\mathbb E[\mathbf 1_A M_{\sigma_k}]$ and $\mathbb E[\mathbf 1_A M_{\tau_k}]$ equal $\mathbb E[\mathbf 1_A M_C]$. Passing to the $L^1$ limits identifies the conditional expectation because $M_\sigma$ is $\mathcal F_\sigma$-measurable. Taking $A=\Omega$ and using the martingale property at times $0,C$ gives the equality of means. The proof uses inclusion of the stopped sigma-algebras, not an identification of their decreasing intersection.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), May 17, 2024, Propositions 1.7 and 1.12–1.13, Theorem 2.8 and Remark 2.9. The bounded martingale conclusion follows by applying the sampling inequality to $M$ and $-M$ stopped at a deterministic bound.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer, 2016, Chapter 3.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 1, Section 3.
