# Monotone decision problem

A monotone decision problem has ordered states and actions and payoffs in which higher actions become relatively more attractive in higher states; these problems underlie orders on experiments weaker than Blackwell's.

**Setting.** States $\Theta\subseteq\mathbb R$, actions $A\subseteq\mathbb R$, a prior $p$ on $\Theta$, and a payoff $u:A\times\Theta\to\mathbb R$. An experiment is a family $\{P_\theta\}_{\theta\in\Theta}$ of laws on $X\subseteq\mathbb R$ with densities $f(x\mid\theta)$.

**Definition (monotone decision problem).** The payoff $u$ satisfies single crossing if for all $a'>a$ and $\theta'>\theta$,

$$
u(a',\theta)-u(a,\theta)\ge 0\ \Rightarrow\ u(a',\theta')-u(a,\theta')\ge 0,
$$

and the same with strict inequalities. It is supermodular if $u(a',\theta')-u(a,\theta')\ge u(a',\theta)-u(a,\theta)$ for all such pairs. A pair $(u,p)$ with single-crossing $u$ is a monotone decision problem.

**Conventions.** The experiment has the monotone likelihood ratio property if $f(x'\mid\theta')f(x\mid\theta)\ge f(x\mid\theta')f(x'\mid\theta)$ for $x'>x$, $\theta'>\theta$. Its value is

$$
V(P;u,p)=\int_X\sup_{a\in A}\int_\Theta u(a,\theta)\,p(d\theta\mid x)\,P(dx),
$$

where $P$ is the marginal of $x$ and $p(\cdot\mid x)$ the posterior.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Lehmann, E. L. (1988). Comparing Location Experiments. The Annals of Statistics 16, 521–533](https://doi.org/10.1214/aos/1176350818)
- [Athey, S. and Levin, J. (2018). The value of information in monotone decision problems. Research in Economics 72, 101–116](https://doi.org/10.1016/j.rie.2017.01.001)
- Agency application: [Kim, S. K. (1995). Efficiency of an Information System in an Agency Model. Econometrica 63, 89–102](https://doi.org/10.2307/2951698)
