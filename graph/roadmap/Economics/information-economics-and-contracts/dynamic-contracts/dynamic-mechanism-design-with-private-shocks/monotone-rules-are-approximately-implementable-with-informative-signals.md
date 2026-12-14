# Monotone decision–action rules are approximately implementable with informative signals

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), suppose the hypotheses of [the uninformative-signal implementation result](monotone-rules-with-agent-optimal-actions-are-implementable-with-uninformative-signals.md) on types, bounds and flow utilities hold, with each decision $x_t$ one-dimensional, but now with informative signals:

1. **genericity**: $f_t$ takes values in an interval $Y_t = [\underline y_t, \overline y_t]$, the signal $s_t$ has density $h_t(\cdot \mid y)$ given $f_t(\theta_t, a_t) = y$, and for every probability measure $\mu$ on $Y_t$ and every $y_0 \in Y_t$ with $\mu(\{y_0\}) \ne 1$, $h_t(\cdot \mid y_0) \ne \int_{Y_t} h_t(\cdot \mid y)\, \mu(dy)$;
2. for every $t$: $\partial_{a_t} \tilde u_t < 0$; there is $K$ with $\partial_{a_t} f_t > 1/K$ and $\partial_{\theta_t} f_t > 1/K$;

    $$
    \partial_{a_t}^2 f_t\, \partial_{\theta_t} f_t \le \partial_{a_t} f_t\, \partial_{a_t}\partial_{\theta_t} f_t;
    $$

    and

    $$
    \partial_{\theta_t}\partial_{x_\tau} \tilde u_t\, \partial_{a_t} f_t \ge \partial_{a_t}\partial_{x_\tau} \tilde u_t\, \partial_{\theta_t} f_t
    $$

    for every $\tau \le t$.

Then every decision–action rule $(\tilde x, \tilde a)$ with each $\tilde x_t : \Theta^t \to X_t$ and $\tilde a_t : \Theta^t \to A_t$ increasing is [approximately implementable](approximate-implementability.md).

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)
- [Monotone rules with agent-optimal actions are implementable when signals are uninformative](monotone-rules-with-agent-optimal-actions-are-implementable-with-uninformative-signals.md)
- [Approximate implementability](approximate-implementability.md)

## Proof depends on

- [Monotone decision rules are implementable under pure adverse selection](monotone-decision-rules-are-implementable-under-pure-adverse-selection.md)
- [Flow utility in terms of the summary statistic is increasing and single-crossing](flow-utility-in-terms-of-the-summary-statistic.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.2, Assumptions 4 and 5 (p. 124), Definition 1 and Proposition 4 (p. 125), with Assumption 0 (p. 115), whose part (iii) is among the bounds of the uninformative-signal page; proof in Appendix A (pp. 136–138), which also uses Theorem 2 of R. P. McAfee and P. J. Reny, "Correlated information and mechanism design", *Econometrica* 60(2) (1992), 395–421. The flow-utility hypotheses are those of the uninformative-signal page, which states single crossing in type and action in its twice-differentiable form and keeps the model's open action sets; the source's informative-signal analysis also uses open action sets. Read in the published version (open access).
