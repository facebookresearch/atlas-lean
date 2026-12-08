# Expected virtual surplus and the relaxed problem

In the setting of [the principal's dynamic mechanism design problem](principal-s-dynamic-mechanism-design-problem.md), for $V_{i0} = V^{\langle\chi,\psi\rangle}_{i0}$ write $V_{i0}(\underline\theta_{i0})$ $= \lim_{\theta \downarrow \underline\theta_{i0}} V_{i0}(\theta)$ whenever $V_{i0}$ is Lipschitz.

1. If a choice rule $\langle\chi,\psi\rangle$ satisfies the dynamic envelope condition ICFOC$_{i,0}$ for every agent $i$ (as every perfect Bayesian incentive-compatible choice rule does), then the principal's expected payoff equals $\mathrm{VS}(\chi) - \sum_{i=1}^n V_{i0}(\underline\theta_{i0})$.
2. In the *relaxed problem*, perfect Bayesian incentive compatibility is replaced by ICFOC$_{i,0}$ for every agent, and the participation constraints by $V_{i0}(\underline\theta_{i0}) \ge 0$ for every agent (12). At a solution of the relaxed problem these constraints hold with equality. If every allocation rule admits a belief system satisfying Conditions B(i)–B(ii), then an allocation rule $\chi^*$ is part of a solution of the relaxed problem if and only if $\chi^*$ maximizes $\mathrm{VS}$ over all allocation rules.

The expected information rent of agent $i$ when his constraint (12) binds is

$$
\mathbb{E}\big[\frac{1}{\eta_{i0}(\tilde\theta_{i0})}\sum_t I_{i,(0),t}\,\partial U_i/\partial\theta_{it}\big]
$$

, so the period-$0$ impulse responses are an important determinant of the rent and, by implication, of the distortions in optimal dynamic mechanisms.

## Proof sketch

(1) Since $V_{i0}(\theta_{i0})$ is the conditional expectation of $U_i + \sum_t \delta^t\psi_{it}$ given $\theta_{i0}$, the tower property gives $\mathbb{E}[U_0 - \sum_i\sum_t\delta^t\psi_{it}]$ $= \mathbb{E}[\sum_{i=0}^n U_i]$ $- \sum_{i=1}^n \mathbb{E}[V_{i0}(\tilde\theta_{i0})]$. By ICFOC$_{i,0}$, $V_{i0}$ is Lipschitz with derivative $D_{i0}$ almost everywhere, where $|D_{i0}| \le A_iB_i$ by U-ELC and F-BIR. On each compact subinterval, $V_{i0}$ is absolutely continuous (scale it to be $1$-Lipschitz), so the fundamental theorem of calculus gives $V_{i0}(\theta) = V_{i0}(\theta') + \int_{\theta'}^{\theta} D_{i0}$; letting $\theta' \downarrow \underline\theta_{i0}$ with dominated convergence gives $V_{i0}(\theta) = V_{i0}(\underline\theta_{i0})$ $+ \int_{\underline\theta_{i0}}^{\theta} D_{i0}$. By Fubini's theorem, justified because $|D_{i0}|$ is bounded and

$$
\int (1 - F_{i0}) = \mathbb{E}[\tilde\theta_{i0} - \underline\theta_{i0}] < \infty
$$

by F-BE,

$$
\mathbb{E}\big[\int_{\underline\theta_{i0}}^{\tilde\theta_{i0}} D_{i0}\big] = \int D_{i0}(q)(1 - F_{i0}(q))\,dq = \mathbb{E}[D_{i0}(\tilde\theta_{i0})/\eta_{i0}(\tilde\theta_{i0})]
$$

. Since period-$0$ types are independent across agents, $D_{i0}(\theta_{i0})$ is the conditional expectation given $\theta_{i0}$ of $\sum_t I_{i,(0),t}\,\partial U_i/\partial\theta_{it}$, and the tower property turns this term into the rent term of $\mathrm{VS}$.

(2) Subtracting the constant $V_{i0}(\underline\theta_{i0})$ from $\psi_{i0}$ leaves ICFOC$_{i,0}$ unchanged and raises the principal's payoff unless the constraint already binds, so (12) binds at a solution, and by part 1 the value of the relaxed problem at $\chi$ is at most $\mathrm{VS}(\chi)$, with equality after the shift. For every allocation rule with a belief system satisfying Conditions B(i)–B(ii), the transfers built from the dynamic envelope formula satisfy ICFOC, so every allocation rule is feasible in the relaxed problem and its best value there is exactly $\mathrm{VS}(\chi)$.

## Depends on

- [The principal's dynamic mechanism design problem](principal-s-dynamic-mechanism-design-problem.md)
- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](../dynamic-envelope-formula/perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)

## Proof depends on

- [Perfect Bayesian incentive compatibility implies the dynamic envelope condition](../dynamic-envelope-formula/perfect-bayesian-incentive-compatibility-implies-the-dynamic-envelope-condition.md)
- [Transfers built from the dynamic envelope formula satisfy it](../dynamic-envelope-formula/payment-construction-satisfies-the-dynamic-envelope-condition.md)
- [A $1$-Lipschitz function on $[a,b]$ is absolutely continuous with essentially bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/absolutely-continuous-on-interval-and-e.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 4, the expression for the principal's payoff, the relaxed problem (12) and the virtual surplus (13) (pp. 626–628), and Section 4.1, the expected rent (p. 631); the existence of belief systems satisfying Conditions B(i)–B(ii) is discussed on p. 613.
