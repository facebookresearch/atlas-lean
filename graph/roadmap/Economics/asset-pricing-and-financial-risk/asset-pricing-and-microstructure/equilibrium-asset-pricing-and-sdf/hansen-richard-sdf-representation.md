# Hansen-Richard representation of linear pricing by a payoff-space SDF

A conditionally linear, continuous pricing rule on a payoff space closed under conditioning information is represented by a unique stochastic discount factor inside the payoff space; every other discount factor projects onto it, and positive discount factors force strictly positive pricing.

**Setting.** Let $\mathcal{G}\subseteq\mathcal{F}$ be the conditioning information and $L^2(\mathcal{F}\mid\mathcal{G})$ the random variables $x$ with $E[x^2\mid\mathcal{G}]<\infty$ almost surely, with conditional inner product $E[xy\mid\mathcal{G}]$. The payoff space $\mathcal{P}\subseteq L^2(\mathcal{F}\mid\mathcal{G})$ is closed under combinations $ax+by$ with $\mathcal{G}$-measurable $a,b$ and complete in the conditional norm. The price map $\pi:\mathcal{P}\to L^0(\mathcal{G})$ is conditionally linear, $\pi(ax+by)=a\pi(x)+b\pi(y)$, and continuous: $E[x_j^2\mid\mathcal{G}]\to0$ almost surely implies $\pi(x_j)\to0$ almost surely.

**Theorem (Hansen and Richard 1987).** There is a unique $p^*\in\mathcal{P}$ with

$$
\pi(x)=E[p^*x\mid\mathcal{G}]\qquad\text{for all }x\in\mathcal{P},
$$

and every [stochastic discount factor](stochastic-discount-factor.md) $m\in L^2(\mathcal{F}\mid\mathcal{G})$ with $\pi(x)=E[mx\mid\mathcal{G}]$ on $\mathcal{P}$ has conditional projection $p^*$ onto $\mathcal{P}$. If such an $m$ is strictly positive, then $\pi(x)>0$ almost surely on $\{P(x>0\mid\mathcal{G})>0\}$ for every $x\ge0$ in $\mathcal{P}$. When $\Omega$ is finite with all states of positive probability, this strict positivity of $\pi$ is also sufficient for a strictly positive $m$ to exist.

## Expansion

- Show that $\mathcal{P}$ with the conditional inner product is a conditional Hilbert module in which conditional projections exist.
- Build $p^*$ by a conditional Riesz representation, using continuity of $\pi$ and $\mathcal{G}$-linearity; uniqueness follows from $E[(p^*-q^*)^2\mid\mathcal{G}]=\pi(p^*-q^*)-\pi(p^*-q^*)=0$.
- The projection property follows from $E[(m-p^*)x\mid\mathcal{G}]=0$ for $x\in\mathcal{P}$; positivity is immediate, and the finite-state converse follows from Stiemke's lemma on each atom of $\mathcal{G}$.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Hansen and Richard, The role of conditioning information in deducing testable restrictions implied by dynamic asset pricing models (1987)](https://doi.org/10.2307/1913601)
