# One-dimensional nonlinear pricing screening model

A principal who cannot observe an agent's type offers a menu of allocation and transfer pairs, and each type picks its preferred pair. This page fixes the one-dimensional model with single-crossing utility underlying monopoly pricing, quality screening and regulation.

**Setting.** The type space is $\Theta=[\underline\theta,\overline\theta]$ with $\underline\theta<\overline\theta$, and types are drawn from a distribution $F$ with a continuous density $f$ satisfying $f(\theta)>0$ for every $\theta\in\Theta$. Allocations lie in $Q=[0,\infty)$, and transfers $t\in\mathbb{R}$ are paid by the agent to the principal. The agent's payoff is $u(q,\theta)-t$, where $u$ is twice continuously differentiable with $u(0,\theta)=0$, $u_q>0$ and $u_\theta\ge 0$. The principal's payoff is $t-c(q)$ with $c$ convex, nondecreasing and $c(0)=0$.

**Definition (Screening model).** A direct mechanism is a pair of measurable maps $(q,t):\Theta\to Q\times\mathbb{R}$. Its indirect utility is $U(\theta)=u(q(\theta),\theta)-t(\theta)$. The mechanism is incentive compatible if

$$
u(q(\theta),\theta)-t(\theta)\ge u(q(\hat\theta),\theta)-t(\hat\theta)\quad\text{for all }\theta,\hat\theta\in\Theta,
$$

and individually rational if $U(\theta)\ge 0$ for every $\theta$, the outside option being the null pair $(0,0)$. The utility satisfies the single-crossing (Spence–Mirrlees) condition if $u_{q\theta}(q,\theta)>0$ on $Q\times\Theta$. The screening problem is to maximize

$$
\int_{\underline\theta}^{\overline\theta}\big(t(\theta)-c(q(\theta))\big)f(\theta)\,d\theta
$$

over incentive-compatible, individually rational mechanisms. The menu offered is the image $\{(q(\theta),t(\theta)):\theta\in\Theta\}$; a type with $q(\theta)=0$ and $t(\theta)=0$ is excluded.

**Remark (standard characterization).** Under single crossing, a mechanism is incentive compatible if and only if $q$ is nondecreasing and

$$
U(\theta)=U(\underline\theta)+\int_{\underline\theta}^{\theta}u_\theta(q(s),s)\,ds\quad\text{for all }\theta\in\Theta.
$$

Since $u_\theta\ge 0$, individual rationality then reduces to $U(\underline\theta)\ge 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mussa and Rosen (1978), Monopoly and product quality, Journal of Economic Theory 18, 301–317](https://doi.org/10.1016/0022-0531(78)90085-6)
- [Maskin and Riley (1984), Monopoly with Incomplete Information, RAND Journal of Economics 15, 171–196](https://doi.org/10.2307/2555674)
