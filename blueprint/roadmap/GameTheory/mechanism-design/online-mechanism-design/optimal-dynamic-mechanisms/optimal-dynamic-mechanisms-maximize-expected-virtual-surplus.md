# Optimal dynamic mechanisms maximize expected virtual surplus

In [the principal's dynamic mechanism design problem](principal-s-dynamic-mechanism-design-problem.md), suppose that the environment is [Markov](../dynamic-envelope-formula/markov-dynamic-environment.md), that Condition F-FOSD holds ($F_{it}(\theta_{it} \mid \theta^{t-1}_i, x^{t-1}_i)$ is nonincreasing in $\theta^{t-1}_i$), and that each $U_i(\theta, x)$ is nondecreasing in $\theta_i$. Let $\chi^*$ maximize the expected dynamic virtual surplus $\mathrm{VS}$, and suppose that with some belief system $\Gamma \in \Gamma(\chi^*)$ (Conditions B(i)–B(ii) and Bayes' rule on positive-probability events) it satisfies [integral monotonicity](../dynamic-envelope-formula/integral-monotonicity-characterizes-implementable-dynamic-allocation-rules.md) in all periods. Then:

1. there is a transfer rule $\psi^*$ such that (a) the direct mechanism $\langle\chi^*,\psi^*\rangle$ has a perfect Bayesian equilibrium with belief system $\Gamma$ in which every agent reports truthfully at every history, and the flow payments $\psi^*_{it}$ can be disclosed to agent $i$; (b) the participation constraints (11) hold; and (c) the participation constraints of the lowest initial types hold with equality, $V^{\langle\chi^*,\psi^*\rangle}_{i0}(\underline\theta_{i0}) = 0$;
2. $\langle\chi^*,\psi^*\rangle$ maximizes the principal's expected payoff among all perfect Bayesian incentive-compatible choice rules that satisfy (11);
3. if $\langle\chi,\psi\rangle$ maximizes the principal's expected payoff among all perfect Bayesian incentive-compatible choice rules that satisfy (11), then $\chi$ maximizes $\mathrm{VS}$.

The assumptions F-FOSD and monotone utilities are used only to show that each $V^{\langle\chi^*,\psi^*\rangle}_{i0}$ is minimized at $\underline\theta_{i0}$.

## Proof sketch

1. By the characterization of implementable allocation rules, the transfers $\psi$ built from the dynamic envelope formula make truthful reporting at every history a perfect Bayesian equilibrium with $\Gamma$, and each $\psi_{it}$ depends only on agent $i$'s own types and allocations, so it can be disclosed to him. Put $\psi^*_{i0} = \psi_{i0}$ $- V^{\langle\chi^*,\psi\rangle}_{i0}(\underline\theta_{i0})$ and $\psi^*_{it} = \psi_{it}$ for $t \ge 1$; a constant change of the period-$0$ payment changes no incentive, which gives (a) and (c). Under F-FOSD the impulse responses are nonnegative almost everywhere (as in the sufficient conditions for integral monotonicity), and $\partial U_i/\partial\theta_{it} \ge 0$ because $U_i$ is nondecreasing in $\theta_i$, so the derivative $D_{i0}$ in the dynamic envelope condition is nonnegative and $V^{\langle\chi^*,\psi^*\rangle}_{i0}$ is nondecreasing, which with (c) gives (b).
2. Every perfect Bayesian incentive-compatible choice rule satisfies ICFOC$_{i,0}$, and (11) implies $V_{i0}(\underline\theta_{i0}) \ge 0$, so every candidate is feasible in the relaxed problem and its payoff is at most $\mathrm{VS}(\chi) \le \mathrm{VS}(\chi^*)$, which is the payoff of $\langle\chi^*,\psi^*\rangle$ by (c).
3. An optimal $\langle\chi,\psi\rangle$ has the same payoff as $\langle\chi^*,\psi^*\rangle$, which is $\mathrm{VS}(\chi^*)$ by part 2, and its payoff is at most $\mathrm{VS}(\chi)$ by the bound in part 2; so $\mathrm{VS}(\chi^*) \le \mathrm{VS}(\chi) \le \mathrm{VS}(\chi^*)$.

## Depends on

- [The principal's dynamic mechanism design problem](principal-s-dynamic-mechanism-design-problem.md)
- [Markov dynamic environment](../dynamic-envelope-formula/markov-dynamic-environment.md)
- [Integral monotonicity characterizes implementable allocation rules in Markov environments](../dynamic-envelope-formula/integral-monotonicity-characterizes-implementable-dynamic-allocation-rules.md)

## Proof depends on

- [Expected virtual surplus and the relaxed problem](expected-virtual-surplus-and-the-relaxed-problem.md)
- [Integral monotonicity characterizes implementable allocation rules in Markov environments](../dynamic-envelope-formula/integral-monotonicity-characterizes-implementable-dynamic-allocation-rules.md)
- [Transfers built from the dynamic envelope formula satisfy it](../dynamic-envelope-formula/payment-construction-satisfies-the-dynamic-envelope-condition.md)
- [Perfect Bayesian incentive compatibility implies the dynamic envelope condition](../dynamic-envelope-formula/perfect-bayesian-incentive-compatibility-implies-the-dynamic-envelope-condition.md)
- [Sufficient conditions for integral monotonicity](../dynamic-envelope-formula/sufficient-conditions-for-integral-monotonicity.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 4, Corollary 2 (i)–(iii), its proof and the remark after it (pp. 628–629).
