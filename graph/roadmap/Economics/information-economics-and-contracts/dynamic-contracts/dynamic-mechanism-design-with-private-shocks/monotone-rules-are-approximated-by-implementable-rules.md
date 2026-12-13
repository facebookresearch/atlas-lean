# Continuous monotone decision–action rules are approximated by implementable ones

Under the hypotheses of [the informative-signal approximate implementation result](monotone-rules-are-approximately-implementable-with-informative-signals.md), suppose in addition that both single-crossing conditions hold strictly:

$$
\partial_{\theta_t} \tilde u_t(\theta_t, a_t, x^t) > \partial_{\theta_t} \tilde u_t(\theta_t, a_t, \hat x^t)
$$

whenever $x^t \ge \hat x^t$ and $x^t \ne \hat x^t$, and

$$
\partial_{\theta_t}\partial_{x_\tau} \tilde u_t\, \partial_{a_t} f_t > \partial_{a_t}\partial_{x_\tau} \tilde u_t\, \partial_{\theta_t} f_t
$$

for every $\tau \le t$. Let $(\tilde x, \tilde a)$ be a decision–action rule with each $\tilde x_t$ and $\tilde a_t$ continuous and increasing. Then for every $\delta > 0$ there is an implementable decision–action rule $(x, a)$ with

$$
\mathbb{E}_{\theta^T} \sum_{t=0}^T \big\| \big(\tilde y_t(\theta^t), \tilde x_t(\theta^t)\big) - \big(y_t(\theta^t), x_t(\theta^t)\big) \big\|^2 < \delta ,
$$

where $\tilde y_t(\theta^t) = f_t(\theta_t, \tilde a_t(\theta^t))$ and $y_t(\theta^t) = f_t(\theta_t, a_t(\theta^t))$.

## Depends on

- [Monotone decision–action rules are approximately implementable with informative signals](monotone-rules-are-approximately-implementable-with-informative-signals.md)

## Proof depends on

- [Monotone decision–action rules are approximately implementable with informative signals](monotone-rules-are-approximately-implementable-with-informative-signals.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.2, Proposition 5 (p. 126); proof in the supplementary Appendix B, where the strict single-crossing conditions are stated as Assumption 6 (supplement pp. 7–12, <http://econtheory.org/supp/2127/supplement.pdf>). Read in the published version and the official supplement (open access).
