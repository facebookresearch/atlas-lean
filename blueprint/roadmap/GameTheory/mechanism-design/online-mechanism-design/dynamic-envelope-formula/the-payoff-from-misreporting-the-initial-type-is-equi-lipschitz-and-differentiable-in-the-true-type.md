# The payoff from misreporting the initial type is equi-Lipschitz and differentiable in the true type

In a regular dynamic environment, fix a state representation as in Condition F-BIR and a choice rule $\langle\chi,\psi\rangle$. Consider the direct mechanism in which, in period $0$, each agent reports his initial type and, in every period $t \ge 1$, the shock $\varepsilon_{it}$, which implements the allocations

$$
\hat\chi_t(\theta_0, \varepsilon^t) = \chi_t\big(Z^t_{(0)}(\theta_0, \hat\chi^{t-1}(\theta_0, \varepsilon^{t-1}), \varepsilon^t)\big)
$$

and payments

$$
\hat\psi_t(\theta_0, \varepsilon^t) = \psi_t\big(Z^t_{(0)}(\theta_0, \hat\chi^{t-1}(\theta_0, \varepsilon^{t-1}), \varepsilon^t)\big)
$$

, defined recursively in $t$. When the other agents report truthfully, agent $i$'s true initial type is $\theta_{i0}$, his initial report is $\hat\theta_{i0}$ and he reports all later shocks truthfully, his payoff is

$$\hat U_i(\hat\theta_{i0}, \theta_{i0}, \theta_{-i,0}, \varepsilon) = U_i\Big(Z_{(0)}\big(\theta_{i0}, \theta_{-i,0}, \hat\chi(\hat\theta_{i0}, \theta_{-i,0}, \varepsilon), \varepsilon\big), \hat\chi(\hat\theta_{i0}, \theta_{-i,0}, \varepsilon)\Big) + \sum_{t \ge 0} \delta^t \hat\psi_{it}(\hat\theta_{i0}, \theta_{-i,0}, \varepsilon^t),$$

and his expected payoff is

$$
W_i(\hat\theta_{i0}, \theta_{i0}) = \mathbb{E}\big[\hat U_i(\hat\theta_{i0}, \theta_{i0}, \tilde\theta_{-i,0}, \tilde\varepsilon)\big]
$$

. Then the functions $W_i(\hat\theta_{i0}, \cdot)$, $\hat\theta_{i0} \in \Theta_{i0}$, are differentiable and equi-Lipschitz on $\Theta_{i0}$, with the common Lipschitz constant $A_i\,\mathbb{E}[\|C_{i,(0)}(\tilde\varepsilon)\|]$, and the derivative at $\theta_{i0} = \hat\theta_{i0}$ is

$$\frac{\partial W_i(\hat\theta_{i0}, \hat\theta_{i0})}{\partial \theta_{i0}} = \mathbb{E}\Big[\sum_{t \ge 0} \frac{\partial U_i(Z_{(0)}(\hat\theta_{i0}, \tilde\theta_{-i,0}, \hat x, \tilde\varepsilon), \hat x)}{\partial \theta_{it}} \cdot \frac{\partial Z_{i,(0),t}(\hat\theta_{i0}, \hat x^{t-1}_i, \tilde\varepsilon^t_i)}{\partial \theta_{i0}}\Big], \qquad \hat x = \hat\chi(\hat\theta_{i0}, \tilde\theta_{-i,0}, \tilde\varepsilon).$$

## Proof sketch

The payments depend on the reports only, so only the first term of $\hat U_i$ depends on $\theta_{i0}$. Fix $\varepsilon$ outside the null set where the bounds of F-BIR fail, so that $|\partial Z_t/\partial\theta_0| \le C_t$ with $\|C\| < \infty$; fix the reports and drop them from the notation. For each $T$, with $Z^T(\theta_0 + h)$ in the first $T+1$ coordinates and $Z_{>T}(\theta_0)$ in the rest, the chain rule (U-D for $U$ in finitely many coordinates, F-BIR for each $Z_t$) gives

$$\Delta_T(h) = \frac{U(Z^T(\theta_0 + h), Z_{>T}(\theta_0)) - U(Z(\theta_0))}{h} - \sum_{t \le T} \frac{\partial U(Z(\theta_0))}{\partial \theta_t} Z_t'(\theta_0) \to 0 \quad (h \to 0).$$

By U-ELC and the mean value inequality,

$$
\big|U(Z^T(\theta_0 + h), Z_{>T}(\theta_0)) - U(Z(\theta_0 + h))\big| \le A \sum_{t > T} \delta^t |Z_t(\theta_0 + h) - Z_t(\theta_0)| \le A |h| \sum_{t > T} \delta^t C_t
$$

, so the first quotient converges, as $T \to \infty$, to $[U(Z(\theta_0 + h)) - U(Z(\theta_0))]/h$ uniformly in $h$; and U-ELC gives $|\partial U/\partial\theta_t| \le A\delta^t$, so the series $\sum_t \frac{\partial U}{\partial\theta_t} Z_t'(\theta_0)$ converges by the Weierstrass M-test with bounds $A\delta^t C_t$. Hence $\Delta_T(h)$ converges uniformly in $h$, and interchanging the limits $h \to 0$ and $T \to \infty$ shows that $\theta_{i0} \mapsto \hat U_i$ is differentiable with derivative the pathwise sum $\sum_t \frac{\partial U}{\partial\theta_t} Z_t'$. By U-ELC and the mean value inequality, $\hat U_i(\hat\theta_{i0}, \cdot, \theta_{-i,0}, \varepsilon)$ is Lipschitz with constant $A_i\|C_{i,(0)}(\varepsilon)\|$, which is integrable by F-BIR; so the difference quotients of $\hat U_i$ are dominated by an integrable function, dominated convergence along $h \to 0$ moves the derivative inside the expectation, and $W_i(\hat\theta_{i0}, \cdot)$ is differentiable with the stated derivative and Lipschitz with constant $A_i\,\mathbb{E}[\|C_{i,(0)}(\tilde\varepsilon)\|]$.

## Depends on

- [Regular dynamic environment](regular-dynamic-environment.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../Analysis/sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Uniform convergence lets iterated limits be interchanged](../../../../Analysis/sequences-and-series/convergence/uniform-convergence-lets-iterated-limits-be-interchanged.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Appendix, proof of Theorem 1 (the fictitious mechanism and the function $W$) and Lemma A.1 with its proof.
