# Trading strategies and superreplication prices under proportional transaction costs

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $(0, \infty)$-valued process on a filtered probability space satisfying the standing assumptions of the page on [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md), and let $\varepsilon > 0$ be the proportional transaction cost: the stock is bought at $(1 + \varepsilon) S_t$ and sold at $S_t / (1 + \varepsilon)$, and the value of a position is computed as below.

- A *trading strategy* is a predictable real-valued process $\theta = (\theta_t)_{t \in [0, T]}$ with $\theta_0 = \theta_T = 0$ whose paths have finite total variation, $\sup \sum_{i=1}^n |\theta_{t_i} - \theta_{t_{i-1}}| < \infty$ almost surely, the supremum over all partitions $0 \le t_0 \le \dots \le t_n = T$. Its *total variation process* is

    $$\operatorname{Var}_s(\theta) = \sup \sum_{i=1}^n |\theta_{t_i} - \theta_{t_{i-1}}|$$

    over partitions of $[0, s]$.

- Its *liquidation value* is

    $$V(\theta) = \int_0^T \theta_t \, dS_t - \varepsilon \int_0^T S_t \, d\operatorname{Var}_t(\theta),$$

    where both integrals are pathwise Riemann–Stieltjes integrals: the second because $S$ is continuous and $\operatorname{Var}(\theta)$ is increasing, the first defined by integration by parts as $-\int_0^T S_t \, d\theta_t$, using $\theta_0 = \theta_T = 0$. For $t \in [0, T]$, $V_t(\theta) = V(\theta 1_{(0, t)})$ is the value after liquidating at time $t$.

- $\theta$ is *$M$-admissible* if $V_t(\theta) \ge -M$ almost surely for all $t \in [0, T]$, and *admissible* if it is $M$-admissible for some $M > 0$; $\mathcal A$ denotes the admissible strategies.
- For a claim $X \in L^0(\mathcal F_T, P)$, the *superreplication price* is

    $$p_\varepsilon(X) = \inf\{x : x + V(\theta) \ge X \text{ a.s. for some } \theta \in \mathcal A\},$$

     and the *static superreplication price* is

    $$p^{\mathrm{st}}_\varepsilon(X) = \inf\{x : x + V(\alpha 1_{(0, T)}) \ge X \text{ a.s. for some } \alpha \in \mathbb R\},$$

     where

    $$V(\alpha 1_{(0, T)}) = \alpha(S_T - S_0) - \varepsilon |\alpha| (S_0 + S_T).$$

     Both increase with $\varepsilon$, and the *asymptotic superreplication prices* are $p_0(X) = \lim_{\varepsilon \downarrow 0} p_\varepsilon(X)$ and

    $$p^{\mathrm{st}}_0(X) = \lim_{\varepsilon \downarrow 0} p^{\mathrm{st}}_\varepsilon(X).$$

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 2.3, Definitions 2.13, 2.14 and 2.18, with Remarks 2.15 and 2.16. The source also describes a numéraire-free notion of admissibility (Remark 2.17), which this page does not state.
