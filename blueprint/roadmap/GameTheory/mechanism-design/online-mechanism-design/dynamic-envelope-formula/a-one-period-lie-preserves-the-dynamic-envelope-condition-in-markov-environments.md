# A one-period lie preserves the dynamic envelope condition in Markov environments

In a [regular Markov environment](markov-dynamic-environment.md), fix an agent $i$, a period $t \ge 0$, a choice rule $\langle\chi,\psi\rangle$ and a belief system $\Gamma \in \Gamma(\chi)$ (Conditions B(i)–B(ii) and Bayes' rule on positive-probability events). For $\hat\theta_{it} \in \Theta_{it}$, let $\chi \circ \hat\theta_{it}$ and $\psi \circ \hat\theta_{it}$ be obtained from $\chi$ and $\psi$ by replacing $\theta_{it}$ with $\hat\theta_{it}$. If $\langle\chi,\psi\rangle$ with $\Gamma$ satisfies the [dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md) ICFOC$_{i,t+1}$, then for every $\hat\theta_{it} \in \Theta_{it}$ the choice rule $\langle\chi\circ\hat\theta_{it}, \psi\circ\hat\theta_{it}\rangle$ with $\Gamma$ satisfies ICFOC$_{i,t}$.

## Proof sketch

Write $\langle\hat\chi,\hat\psi\rangle$ $= \langle\chi\circ\hat\theta_{it}, \psi\circ\hat\theta_{it}\rangle$. Because the environment is Markov, agent $i$'s continuation payoff from period $t+1$ does not depend on whether his period-$t$ report was truthful, so $\langle\hat\chi,\hat\psi\rangle$ with $\Gamma$ also satisfies ICFOC$_{i,t+1}$. Using a state representation and the tower property, the expected payoff from truthful reporting under $\langle\hat\chi,\hat\psi\rangle$ at $(\theta^{t-1}, \theta_{it})$ is the expectation, over the other agents' period-$t$ types drawn from agent $i$'s beliefs and the kernels and over the shock $\varepsilon_{i,t+1}$, of $V^{\langle\hat\chi,\hat\psi\rangle,\Gamma}_{i,t+1}$ at the period-$t+1$ history whose current type is $Z_{i,(t),t+1}(\theta_{it}, \hat\chi^t_i, \varepsilon_{i,t+1})$. By the chain rule, the derivative of the integrand in $\theta_{it}$ is the direct effect $\mathbb{E}[\partial U_i/\partial\theta_{it}]$ (since $\hat\chi$ and $\hat\psi$ do not depend on $\theta_{it}$ and the environment is Markov) plus $D^{\hat\chi,\Gamma}_{i,t+1}$ times $\partial Z_{i,(t),t+1}/\partial\theta_{it}$ (by ICFOC$_{i,t+1}$). These derivatives are bounded by U-ELC, ICFOC$_{i,t+1}$ and F-BIR, so dominated convergence passes the derivative through the expectation. Expressing the result with impulse responses (formula (2)) and using that, in a Markov environment, $I_{i,(t),t+1} I_{i,(t+1),\tau} = I_{i,(t),\tau}$, gives $D^{\hat\chi,\Gamma}_{it}$, which is ICFOC$_{i,t}$.

## Depends on

- [Markov dynamic environment](markov-dynamic-environment.md)
- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Appendix, proof of Theorem 3, Lemma A.3 with its proof (pp. 646–647).
