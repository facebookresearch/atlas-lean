# Policy classes and the arg max oracle for i.i.d. contextual bandits

Let $A$ be a set of $K\ge 1$ actions and $\Pi$ a finite nonempty set of policies $\pi:X\to A$ on a context space $X$.
In each round $t\ge 1$ a pair $(x_t,r_t)$ is drawn independently of the past from the same law $D$ on $X\times[0,1]^A$.
The learner sees $x_t$, chooses $a_t$ according to a distribution $p_t$ based on the past and $x_t$, and sees only $r_t(a_t)$ of the rewards.
The history $H_t$ records $(x_i,a_i,r_i(a_i),p_i(a_i))$ for $1\le i\le t$.

Write $R(\pi)=\mathbb E_{(x,r)\sim D}[r(\pi(x))]$ and fix $\pi^\star$ maximizing $R$ over $\Pi$.
The one-round expected regret of $\pi$ is $R(\pi^\star)-R(\pi)$. The learner's cumulative regret after $T$ rounds uses the realized rewards of this fixed comparator:

$$
\operatorname{Reg}_T=\sum_{t=1}^T\bigl(r_t(\pi^\star(x_t))-r_t(a_t)\bigr).
$$

An **arg max oracle** (AMO) gives access to $\Pi$ by cost-sensitive classification in reward form.
A query consists of a finite sequence of contexts $z_i\in X$ with nonnegative score vectors $u_i\in[0,\infty)^A$, not necessarily bounded by one.
The oracle returns a policy in

$$
\arg\max_{\pi\in\Pi}\sum_i u_i(\pi(z_i)).
$$

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://proceedings.mlr.press/v32/agarwalb14.pdf), ICML 2014, PMLR 32(2), pp. 1638-1646, §§2.1 and 2.3 (Definition 1 and footnote 4).
