# Mengersen-Tweedie theorem: uniform ergodicity of the independence sampler

For a target that is not concentrated at a single point, the independence Metropolis-Hastings sampler is uniformly ergodic exactly when the proposal density dominates a multiple of the target, and then converges in total variation at geometric rate one minus that multiple.

**Theorem (Mengersen–Tweedie).** Let $\pi$ be a probability density with respect to a $\sigma$-finite measure $\lambda$ on $\mathcal{X}$, fix versions of $\pi$ and of a probability density $q$, and let $\mathcal{X}_+=\{x:\pi(x)>0\}$. Let $P$ be the independence Metropolis–Hastings kernel on $\mathcal{X}_+$: from $x$ propose $y\sim q$ and accept with probability

$$
\alpha(x,y)=\min\Bigl\{1,\frac{\pi(y)q(x)}{\pi(x)q(y)}\Bigr\}\quad(q(y)>0),\qquad\alpha(x,y)=0\quad(q(y)=0).
$$

1. If there is $\beta>0$ with $q(x)\ge\beta\,\pi(x)$ for every $x\in\mathcal{X}_+$, then for every $x\in\mathcal{X}_+$ and $n\ge1$, $\|P^n(x,\cdot)-\pi\|_{TV}\le(1-\beta)^n$.
2. If $q\ge\beta\pi$ holds only $\lambda$-almost everywhere on $\mathcal{X}_+$, let $G=\{x\in\mathcal{X}_+:q(x)\ge\beta\pi(x)\}$. Then $\pi(G)=1$, $P(x,\mathcal{X}_+\setminus G)=0$ and $\|P^n(x,\cdot)-\pi\|_{TV}\le(1-\beta)^n$ for every $x\in G$ and $n\ge1$.
3. If $\pi$ is not concentrated at a single point and $\operatorname{ess\,inf}_\pi\,q/\pi=0$, then $P$ is not geometrically ergodic.

The domination is needed at the starting state itself: for the uniform target on $[0,1]$ and a proposal equal to it except $q(0)=\tfrac12$, the almost-everywhere condition holds with $\beta=1$, but from $0$ the chain rejects with probability $\tfrac12$.

## Expansion

Recall the Metropolis–Hastings kernel and its reversibility for $\pi$. For part 1, show $P(x,\cdot)\ge\beta\pi(\cdot)$ for every $x\in\mathcal{X}_+$, by bounding $q(y)\alpha(x,y)\ge\min\{q(y),\pi(y)q(x)/\pi(x)\}\ge\beta\pi(y)$ using $q(y)\ge\beta\pi(y)$ and $q(x)/\pi(x)\ge\beta$ at the current state, and conclude by the coupling inequality. For part 2, note that $\mathcal{X}_+\setminus G$ is $\lambda$-null because $\pi>0$ on it and $\pi(\mathcal{X}_+\setminus G)=0$, so accepted proposals land in $G$, and the minorization holds for $\lambda$-almost every $y$ from each $x\in G$. For part 3, construct sets of small $q/\pi$ on which the chain is stuck with probability bounded away from zero for arbitrarily long times, contradicting a geometric rate.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)
- [Small sets and minorization conditions](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)

## Sources

- K. L. Mengersen and R. L. Tweedie, *Rates of convergence of the Hastings and Metropolis algorithms*, Annals of Statistics 24(1) (1996), 101–121, Theorem 2.1, <https://doi.org/10.1214/aos/1033066201>.
