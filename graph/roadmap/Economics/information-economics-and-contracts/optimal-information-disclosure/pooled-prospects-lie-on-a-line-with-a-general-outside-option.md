# Pooled prospects lie on a line with a general outside option

In [the model with a general outside option](pooling-two-prospects-with-a-general-outside-option.md), where the outside option has distribution function $G$ and the Sender's payoff is

$$
\sum_{s : q_s > 0} q_s\, \mathbb{E}[\pi \mid s]\, G(\mathbb{E}[v \mid s]),
$$

let $\langle \sigma, S \rangle$ maximize the Sender's payoff and let $s$ be a signal with $q_s > 0$ such that $G$ is differentiable at $\bar v = \mathbb{E}[v \mid s]$ with $G'(\bar v) > 0$. Then the payoffs $\{(\pi_i, v_i) : i \in P_s\}$ of the prospects pooled by $s$ lie on a line.

## Proof sketch

Suppose not, and write $(\bar\pi, \bar v) = \mathbb{E}[(\pi, v) \mid s]$. The convex hull $H$ of the pooled payoffs has nonempty interior containing $(\bar\pi, \bar v)$, because the posterior is a combination of them with positive weights. For small $\delta_1, \delta_2 > 0$ write

$$
(\bar\pi, \bar v) - (\delta_1, \delta_2) = \sum_{i \in P_s} \lambda_i (\pi_i, v_i)
$$

with $\lambda \in \Delta(P_s)$, and for small $\varepsilon > 0$ split $s$ into $s_1$, which receives mass $\varepsilon\lambda_i$ of each pooled prospect $i$, and $s_2$, which receives the rest. With $\kappa = \varepsilon/(q_s - \varepsilon)$ the posteriors are $(\bar\pi, \bar v) - (\delta_1, \delta_2)$ and $(\bar\pi, \bar v) + \kappa(\delta_1, \delta_2)$, and the Sender's gain is

$$
\Phi(\delta_2) = \frac{\varepsilon (q_s - \varepsilon)}{q_s}(1 + \kappa)\delta_1\big(G(\bar v + \kappa\delta_2) - G(\bar v - \delta_2)\big) - q_s \bar\pi\Big(G(\bar v) - \frac{\varepsilon}{q_s} G(\bar v - \delta_2) - \frac{q_s - \varepsilon}{q_s} G(\bar v + \kappa\delta_2)\Big) .
$$

Here $\Phi(0) = 0$, and since $\kappa(q_s - \varepsilon) = \varepsilon$ the derivative of the second term at $\delta_2 = 0$ vanishes, so

$$
\Phi'(0) = \frac{\varepsilon(q_s - \varepsilon)}{q_s}(1 + \kappa)^2 \delta_1 G'(\bar v) > 0.
$$

A small $\delta_2 > 0$ then gives a strictly better rule, a contradiction.

## Depends on

- [Pooling two prospects when the outside option has a general distribution](pooling-two-prospects-with-a-general-outside-option.md)

## Proof depends on

None: the proof compares payoffs directly.

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section V.B, Lemma 12, with its proof in Appendix C. This page assumes $G'(\bar v) > 0$ at the posterior value, which the proof uses. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
