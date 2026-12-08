# Finite economies inherit microeconomic tail risks

Let $\epsilon_1, \dots, \epsilon_n$ be independent, identically distributed, symmetric about $0$, with standard deviation $1$. Suppose they exhibit [tail risks](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md): $r_\epsilon(\tau) = \log\Pr(\epsilon_1 < -\tau)/\log\Phi(-\tau) \to 0$ as $\tau \to \infty$. Let $v \in \mathbb{R}^n_{\ge 0}$ with $v \ne 0$, and let $y = \sum_iv_i\epsilon_i$ and $\sigma = \operatorname{stdev}(y) = \|v\|$.

**Theorem.** $R(\tau) = \log\Pr(y < -\tau\sigma)/\log\Phi(-\tau) \to 0$ as $\tau \to \infty$. So every economy with finitely many sectors, whose aggregate output has this form by [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), exhibits macroeconomic tail risks.

**Proof.**

- *A lower bound on the tail.* Pick $k$ with $v_k = \max_iv_i > 0$, and let $S = \sum_{i \ne k}v_i\epsilon_i$. $S$ is symmetric about $0$ and independent of $\epsilon_k$, so $\Pr(S \le 0) \ge 1/2$. With $c = \sigma/v_k \ge 1$,

    $$\Pr(y < -\tau\sigma) \ge \Pr(\epsilon_k < -c\tau,\ S \le 0) \ge \tfrac12\Pr(\epsilon_1 < -c\tau).$$

- *The ratio.* For $\tau$ large, both $\log\Pr(y < -\tau\sigma)$ and $\log\Phi(-\tau)$ are negative, so $R(\tau) \ge 0$, and

    $$0 \le R(\tau) \le \frac{\log 2}{-\log\Phi(-\tau)} + r_\epsilon(c\tau)\,\frac{\log\Phi(-c\tau)}{\log\Phi(-\tau)}.$$

    The first term tends to $0$, and $r_\epsilon(c\tau) \to 0$. It remains to show that $\log\Phi(-c\tau)/\log\Phi(-\tau) \to c^2$.

- *Normal tail bounds.* For $x > 0$ with density $\varphi$:
    - the upper bound

        $$\Phi(-x) = \int_x^\infty\varphi \le \int_x^\infty(t/x)\varphi(t)\,dt = \varphi(x)/x;$$

    - $\Phi(-x) \ge \int_x^{x+1}\varphi \ge \varphi(x+1)$.

    Hence

    $$x^2/2 + \log x + \log\sqrt{2\pi} \le -\log\Phi(-x) \le (x+1)^2/2 + \log\sqrt{2\pi},$$

    so $-\log\Phi(-x) = \frac{x^2}{2}(1 + o(1))$, and the ratio tends to $c^2$. ∎

## Depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)
- [Tail ratio and tail risk of a random variable](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section II.B, Proposition 2, with its proof in Appendix A, Section B. Pages 64 and 87.
