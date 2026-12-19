# Koutsougeras-Yannelis incentive compatibility of the private core

In two-agent differential information economies, private core allocations are coalitionally Bayesian incentive compatible: no agent can gain by misreporting a state that the other agent cannot distinguish, because measurability makes such misreports change nothing.

**Setting.** Use the differential information economy of the private core page with $I=\{1,2\}$, and consider allocations that are exactly feasible: $x_1(\omega)+x_2(\omega)=e_1(\omega)+e_2(\omega)$ for all $\omega$, with $x_i$ $\mathcal{F}_i$-measurable. For $\omega\in\Omega$ write $\mathcal{F}_i(\omega)$ for the cell of $\mathcal{F}_i$ containing $\omega$.

**Definition (Coalitional Bayesian incentive compatibility).** An allocation $x$ is CBIC if there are no nonempty coalition $S\subsetneq I$ and states $a\ne b$ with $b\in\mathcal{F}_j(a)$ for all $j\notin S$ such that, for every $i\in S$, the bundle $e_i(a)+x_i(b)-e_i(b)$ lies in $\mathbb{R}^L_+$ and

$$
u_i\big(a,\,e_i(a)+x_i(b)-e_i(b)\big)>u_i\big(a,\,x_i(a)\big).
$$

**Theorem (Koutsougeras and Yannelis 1993).** In a two-agent economy, every exactly feasible private core allocation is CBIC.

**Proof.** The only proper coalitions are $\{1\}$ and $\{2\}$; take $S=\{i\}$ and $j\ne i$, and $b\in\mathcal{F}_j(a)$. Measurability gives $x_j(a)=x_j(b)$ and $e_j(a)=e_j(b)$, so exact feasibility yields

$$
x_i(b)-e_i(b)=e_j(b)-x_j(b)=e_j(a)-x_j(a)=x_i(a)-e_i(a).
$$

Hence $e_i(a)+x_i(b)-e_i(b)=x_i(a)$ and the strict inequality cannot hold.

**Remarks.** The source also shows that the private core rewards superior information, in contrast with fully revealing rational expectations equilibria.

## Depends on

- [Yannelis nonemptiness of the private core](yannelis-private-core.md)

## Proof depends on

None.

## Sources

- Koutsougeras, L. C. and Yannelis, N. C. (1993). [Incentive compatibility and information superiority of the core of an economy with differential information, *Economic Theory* 3, 195-216](https://doi.org/10.1007/bf01212914).
