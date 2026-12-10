# Face-lifting: asymptotic superreplication prices are given by the concave envelope

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $(0, \infty)$-valued process with [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md), and let $g : (0, \infty) \to \mathbb R$ be lower semicontinuous and bounded from below, with concave envelope $\hat g$, the smallest concave function $(0, \infty) \to (-\infty, \infty]$ with $\hat g \ge g$. Then the [asymptotic superreplication price](trading-strategies-and-superreplication-prices.md) of the European claim $g(S_T)$ is

$$p_0(g(S_T)) = \hat g(S_0).$$

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Trading strategies and superreplication prices under proportional transaction costs](trading-strategies-and-superreplication-prices.md)

## Proof depends on

- [Consistent price systems push expected payoffs up to the concave envelope](consistent-price-systems-push-expected-payoffs-to-the-concave-envelope.md)
- [Static superreplication bound by the concave envelope](static-superreplication-bound-by-the-concave-envelope.md)

## Proof route

The proof establishes the chain

$$\lim_\varepsilon p_\varepsilon(g(S_T)) \ge \lim_\varepsilon \sup_{\tilde P \in \mathcal P_\varepsilon} E_{\tilde P}[g(S_T)] \ge \hat g(S_0) \ge p^{\mathrm{st}}_0(g(S_T)) \ge p_0(g(S_T)).$$

- The first inequality rests on the bound

    $$p_\varepsilon(g(S_T)) \ge \sup_{\tilde P \in \mathcal P_\varepsilon} E_{\tilde P}[g(S_T)].$$

    For an admissible $\theta$ and $(\tilde S, \tilde P) \in \mathcal Z_\varepsilon$, the proof shows $V(\theta) \le \int_0^T \theta_t \, d\tilde S_t$ and uses that $\int \theta \, d\tilde S$, defined for a predictable strategy of finite variation and a martingale $\tilde S$, is a $\tilde P$-supermartingale because it is bounded from below.

- The second inequality is the linked expected-payoff bound.
- The third and fourth follow from the linked static bound. Here $\hat g$ is nondecreasing, because a concave function on $(0, \infty)$ that decreased somewhere would tend to $-\infty$, while $\hat g \ge g$ is bounded below; so $\hat g'_+(S_0) \ge 0$, the static hedge holds a long position $\beta \ge 0$, and

    $$V_t(\beta 1_{(0, T)}) = \beta(1 - \varepsilon) S_t - \beta(1 + \varepsilon) S_0 \ge -\beta(1 + \varepsilon) S_0,$$

    so it is admissible and $p_\varepsilon \le \hat g(S_0) + 4 \varepsilon \hat g'_+(S_0) S_0$ for $\varepsilon \le 1/2$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Theorem 1.3 and its proof in Section 2.3, inequality (17), Propositions 2.20 and 2.21, and Remark 2.19.
