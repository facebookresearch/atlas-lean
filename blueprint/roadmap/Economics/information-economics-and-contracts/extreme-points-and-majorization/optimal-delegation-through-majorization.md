# Optimal delegation through majorization

An agent privately observes $\theta \sim F$ with support $[0, 1]$ and density $f$; the agent's utility from action $a$ is $-(\theta - a)^2$ and the principal's is $-(\gamma(\theta) - a)^2$ for a bounded $\gamma$, with $\Lambda = \sup_{\theta, \hat\theta \in [0, 1]} |\theta - \gamma(\hat\theta)|$. A direct mechanism assigns to each report a lottery over actions with mean $\mu_M(\theta)$ and variance $\sigma_M^2(\theta)$; it is undominated if no mechanism with a single lottery gives the principal a higher payoff. Let

$$
\underline a = -\sqrt{2\operatorname{Var}(\gamma(\theta)) + 2\Lambda^2},
$$

$\bar a = 1 + \sqrt{2\operatorname{Var}(\gamma(\theta)) + 2\Lambda^2}$, $a^\ast$ the identity on $[\underline a, \bar a]$, and $\mathrm{MPC}(a^\ast)$ as in [majorization](majorization-and-sets-of-mean-preserving-spreads-and-contractions.md) with $[0, 1]$ replaced by $[\underline a, \bar a]$. Then:

1. an undominated mechanism $M$ is incentive compatible if and only if $(\mu_M, \sigma_M^2)$ extends to $(\tilde\mu, \tilde\sigma^2)$ on $[\underline a, \bar a]$ with $\tilde\mu(\underline a) = \underline a$, $\tilde\mu(\bar a) = \bar a$, $\tilde\sigma^2(\underline a) = \tilde\sigma^2(\bar a) = 0$, $\tilde\mu \in \mathrm{MPC}(a^\ast)$ and

    $$
    \tilde\sigma^2(\theta) = -(\tilde\mu(\theta) - \theta)^2 - 2\int_{\underline a}^\theta (\tilde\mu(s) - s)\, ds;
    $$

2. for such an extension the principal's expected utility is

    $$
    V_P(\tilde\mu) = 2\int_{\underline a}^{\bar a} J(\theta)\tilde\mu(\theta)\, d\theta + K,
    $$

    where $J = 1$ on $[\underline a, 0)$, $J(\theta) = 1 - F(\theta) + (\gamma(\theta) - \theta)f(\theta)$ on $[0, 1]$, $J = 0$ on $(1, \bar a]$, and

    $$
    K = \int_0^1 [(\theta^2 - \gamma(\theta)^2)f(\theta) - 2\theta(1 - F(\theta))]\, d\theta + \underline a^2;
    $$

3. the principal's problem is to maximize $V_P$ over $\mathrm{MPC}(a^\ast)$, and an extreme point of $\mathrm{MPC}(a^\ast)$ is optimal;
4. a mechanism whose mean is an extreme point, with intervals $[\underline\theta_i, \bar\theta_i)$ and subintervals $[\underline y_i, \bar y_i)$ as in [the extreme points of mean-preserving contractions](extreme-points-of-the-mean-preserving-contractions-of-a-function.md), is implemented by letting the agent choose any action in

    $$
    [\underline a, \bar a] \setminus \bigcup_i (\underline\theta_i, \bar\theta_i)
    $$

    together with, for each $i$ with $\underline y_i < \bar y_i$, a lottery with mean $v_i$ and variance $(\bar\theta_i - \bar y_i)^2 - (\bar y_i - v_i)^2$.

## Depends on

- [Majorization and sets of mean-preserving spreads and contractions](majorization-and-sets-of-mean-preserving-spreads-and-contractions.md)
- [Extreme points of the mean-preserving contractions of a function](extreme-points-of-the-mean-preserving-contractions-of-a-function.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 4.3, Proposition 5, Proposition 6, Corollary 3 and Remark 1. The source's proofs use Lemma A.2, the envelope characterization of incentive compatibility and an existence argument for an optimal extreme point.
