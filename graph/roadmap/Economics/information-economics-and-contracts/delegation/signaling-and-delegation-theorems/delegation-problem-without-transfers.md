# Delegation problem without transfers

A principal who cannot pay transfers commits to a set of permissible actions; a privately informed agent with biased preferences then picks its favorite action from that set, and the principal chooses the set to maximize expected payoff.

**Setting.** The state $\theta\in\Theta=[\underline{\theta},\overline{\theta}]$ has distribution $F$ with continuous density $f>0$ and is observed only by the agent. Actions are $a\in\mathbb{R}$. Payoffs are $U_P(a,\theta)$ and $U_A(a,\theta)$, each continuous and strictly concave in $a$. The leading case is

$$
U_P(a,\theta)=-(a-\theta)^2,\qquad U_A(a,\theta)=-(a-\theta-b)^2,\qquad b\ne0 .
$$

**Definition (delegation set).** A delegation set is a nonempty closed set $D\subseteq\mathbb{R}$ on which each $U_A(\cdot,\theta)$ attains its maximum. The agent chooses

$$
a_D(\theta)\in\arg\max_{a\in D}U_A(a,\theta),
$$

breaking ties in the principal's favor, and the principal chooses $D$ to maximize $\mathbb{E}[U_P(a_D(\theta),\theta)]$. Interval delegation uses $D=[\underline{a},\overline{a}]$; threshold (cap) delegation uses $D=(-\infty,\overline{a}]$ or $D=[\underline{a},\infty)$.

**Conventions.** Without transfers, the range of a deterministic incentive-compatible direct rule is a menu on which each assigned action maximizes that type's utility. If the range is closed and the rule uses the same principal-favoring tie-breaking selection as the delegation game, the menu implements the rule. With weak incentive compatibility alone, changing agent ties can change the implemented outcome.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Amador, Werning and Angeletos (2006), Commitment vs. Flexibility, Econometrica 74](https://doi.org/10.1111/j.1468-0262.2006.00666.x)
- [Frankel (2014), Aligned Delegation, American Economic Review 104](https://doi.org/10.1257/aer.104.1.66)
- Related incentive-compatibility background: [Mailath (1987), Econometrica 55](https://doi.org/10.2307/1913560)
