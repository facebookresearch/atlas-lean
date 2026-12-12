# Additive Random Utility Discrete Choice Model

An **additive random utility model** (ARUM) for a finite choice set $\mathcal{J} = \{1, \dots, J\}$, $J \ge 2$, assigns to each alternative $j$ the utility

$$
U_j = V_j + \varepsilon_j ,
$$

where $V = (V_1, \dots, V_J) \in \mathbb{R}^J$ is the **systematic utility** and $\varepsilon = (\varepsilon_1, \dots, \varepsilon_J)$ is a random vector with an absolutely continuous distribution on $\mathbb{R}^J$, so that ties occur with probability zero. The agent chooses an alternative maximizing $U_j$, and the **choice probabilities** are

$$
P_j(V) = \Pr\Big(U_j \gt U_k \text{ for all } k \ne j\Big), \qquad j \in \mathcal{J}.
$$

**Conditional logit specification.** In the conditional logit model, each alternative has an observed attribute vector $x_j \in \mathbb{R}^d$, the systematic utility is $V_j = x_j^\top \beta$ for a parameter $\beta \in \mathbb{R}^d$, and the choice probabilities are

$$
P_j = \frac{\exp(x_j^\top \beta)}{\sum_{k=1}^{J} \exp(x_k^\top \beta)} .
$$

**Type I extreme value distribution.** A real random variable $\varepsilon$ has the standard **type I extreme value** (Gumbel) distribution when

$$
\Pr(\varepsilon \le x) = \exp\!\left(-e^{-x}\right), \qquad x \in \mathbb{R}.
$$

Its density is $e^{-x}\exp(-e^{-x})$ and its mean is the Euler–Mascheroni constant $\gamma$. A location shift by $a$ gives the distribution function $\exp(-e^{-(x-a)})$.

**Independence of irrelevant alternatives.** A system of choice probabilities satisfies independence of irrelevant alternatives (IIA) when, for any two alternatives $j$ and $k$ in a choice set, the ratio $P_j / P_k$ does not depend on which other alternatives are available or on their systematic utilities.

**Expected maximum utility.** The function $V \mapsto \mathbb{E}\big[\max_{j \in \mathcal{J}} U_j\big]$ is the social surplus or inclusive value of the choice situation; when it is finite and differentiable, its partial derivatives with respect to $V_j$ equal the choice probabilities $P_j(V)$ (the Williams–Daly–Zachary property).

## Depends on

None.

## Sources

- Daniel McFadden, "Econometric analysis of qualitative response models", in Z. Griliches and M. D. Intriligator (eds.), *Handbook of Econometrics*, Vol. 2, Ch. 24, 1984, [doi:10.1016/s1573-4412(84)02016-x](https://doi.org/10.1016/s1573-4412(84)02016-x).
- Daniel McFadden, "Economic Choices", *The American Economic Review* 91(3):351–378, 2001, [doi:10.1257/aer.91.3.351](https://doi.org/10.1257/aer.91.3.351).
