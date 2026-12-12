# Growth with a finite energy resource and input-saving technology

In the model of Hassler, Krusell and Olovsson, a representative household maximizes $\sum_{t \ge 0} \beta^t (c_t^{1-\sigma} - 1)/(1-\sigma)$, with discount factor $\beta$ and $\sigma > 0$ governing risk aversion ($\log c_t$ at $\sigma = 1$); $\beta$ times the growth factor of consumption raised to the power $1 - \sigma$ is assumed to be less than one. Output combines a capital composite and fossil energy $e_t$ through the nested CES function

$$
y_t = F(A_t k_t^\alpha, A_{et} e_t) = \Big[(1 - \gamma)\big(A_t k_t^\alpha\big)^{\frac{\varepsilon - 1}{\varepsilon}} + \gamma\big(A_{et} e_t\big)^{\frac{\varepsilon - 1}{\varepsilon}}\Big]^{\frac{\varepsilon}{\varepsilon - 1}},
$$

with $\alpha \in (0,1)$, share parameter $\gamma \in (0, 1)$, elasticity of substitution $\varepsilon > 0$, $\varepsilon \ne 1$, and labour normalized to one; $A_t$ and $A_{et}$ are the capital-saving and energy-saving technology levels. The ranges $\beta \in (0, 1)$, $\sigma > 0$, $\gamma \in (0, 1)$ and $0 < \varepsilon < \infty$, $\varepsilon \ne 1$, are this page's choices: the source does not state them, and it treats $\varepsilon = 0$ and $\varepsilon = \infty$ as limiting cases. Resources satisfy $c_t + k_{t+1} = y_t + (1 - \delta) k_t$ with $\delta \in (0,1)$, and fossil fuel is costless to extract from a finite stock: $e_t \ge 0$ and $\sum_{t \ge 0} e_t \le R_0$, so the remaining stock $R_t = R_0 - \sum_{s < t} e_s$ is nonnegative. The source imposes these nonnegativity constraints and omits them from its statement because they do not bind.

*Exogenous technology:* $A_t = g_A^t$ and $A_{et} = g_{Ae}^t$ with growth factors $g_A, g_{Ae}$ strictly positive and finite. *Directed technology:* growth factors are chosen subject to $G(A_{t+1}/A_t, A_{e,t+1}/A_{et}) = 0$ with $G$ strictly increasing in both arguments, constant returns to scale, quasi-concave and twice differentiable; the source parametrizes this frontier as $A_{t+1}/A_t = f(n_t)$ and $A_{e,t+1}/A_{et} = f_e(1 - n_t)$, where $n_t$ is the share of a fixed research effort devoted to capital saving. The energy income share is $A_{et} e_t F_2/F$.

An *asymptotic constant growth path* (ACGP) is a limit solution of the planner's optimality conditions, transversality conditions included, along which all variables grow at constant, possibly different, rates. An *exact balanced growth path* (EBGP) is a solution of the same conditions that, for suitable initial conditions, has exact balanced growth at all times, with capital, consumption and output growing at the same rate and the energy income share constant and strictly between zero and one. Limit behaviour that is not asymptotically of constant-growth type (cycles, chaos, explosive paths) is not considered.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Hassler, P. Krusell and C. Olovsson, "Directed technical change as a response to natural resource scarcity", *Journal of Political Economy* 129(11):3039–3072, 2021, <https://doi.org/10.1086/715849>; published version on a coauthor's website: equation (1), Section IV.A (equations (4)–(6), definitions of ACGP and EBGP, footnote 15), Section IV.B (the menu $G$, equations (7)–(10)).
