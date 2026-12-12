# Einy-Moreno-Shitovitz private core equivalence

In atomless exchange economies with differential information and finitely many states, the private core coincides with the set of Walrasian expectations equilibrium allocations, extending Aumann's core equivalence to private information.

**Setting.** Agents form an atomless probability space $(A,\mathcal{A},\nu)$; the state space $\Omega$ is finite with prior $\mu(\omega)>0$. Agent $t$ has an information partition $\mathcal{F}_t$ of $\Omega$, depending measurably on $t$, an endowment $e(t,\cdot)$ that is $\mathcal{F}_t$-measurable with $e$ integrable and $\int_Ae(t,\omega)\,d\nu(t)\gg 0$ for every $\omega$, and utilities $u(t,\omega,\cdot)$ continuous and strictly increasing on $\mathbb{R}^L_+$, jointly measurable. Ex ante utility is $V_t(x)=\sum_\omega\mu(\omega)u(t,\omega,x(\omega))$. An allocation is an integrable $x$ with each $x(t,\cdot)$ $\mathcal{F}_t$-measurable and $\int_Ax(t,\omega)\,d\nu\le\int_Ae(t,\omega)\,d\nu$ for all $\omega$. A coalition $S\in\mathcal{A}$ with $\nu(S)>0$ blocks $x$ if some measurable $y$ satisfies $\int_Sy(t,\omega)\,d\nu\le\int_Se(t,\omega)\,d\nu$ for all $\omega$ and $V_t(y(t,\cdot))>V_t(x(t,\cdot))$ for almost all $t\in S$.

**Theorem (Einy, Moreno and Shitovitz 2001).** Assume the economy satisfies the source's irreducibility hypothesis. For a private block, require the blocking plan $y(t,\cdot)$ to be $\mathcal{F}_t$-measurable for almost every trader in the coalition. The private core then equals the set of Walrasian expectations equilibrium allocations:

$$
\mathcal{C}_{\mathrm{priv}}=\mathcal{W}_{\mathrm{exp}}.
$$

## Expansion

- Inclusion of equilibria in the private core: a blocking coalition's plans would cost more than its endowments at equilibrium state-contingent prices, using strict monotonicity.
- For the converse, given a private core allocation, form for each agent the set of measurable net trades strictly preferred, and integrate.
- Lyapunov's convexity theorem makes the integral convex in the finite-dimensional space of state-contingent bundles; no blocking implies it misses the negative orthant.
- Separate by state-contingent prices and show almost every agent maximizes on her budget set, using positivity of aggregate endowments.

## Depends on

- [Radner equilibrium with differential information](radner-differential-information.md)
- [Yannelis nonemptiness of the private core](yannelis-private-core.md)

## Proof depends on

None.

## Sources

- Einy, E., Moreno, D. and Shitovitz, B. (2001). [Competitive and core allocations in large economies with differential information, *Economic Theory* 18, 321-332](https://doi.org/10.1007/pl00004186).
