# Pooling segments of a profit-maximizing rule do not cross

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), the *pooling segment* of a signal $s$ with $q_s > 0$ is the convex hull of $\{(\pi_i, v_i) : i \in P_s\}$; for a profit-maximizing rule it is a segment or a point, by [the collinearity of pooled prospects](pooled-prospects-lie-on-a-line-without-strict-order.md). Let $\langle \sigma, S \rangle$ be a profit-maximizing disclosure rule and $s_1 \ne s_2$ two of its signals sent with positive probability whose pooling segments do not lie on one line. If the two pooling segments intersect, they intersect only at a common end point.

## Proof sketch

Suppose the segments meet at a point $x$ that is not an end point of both. Then there are $a_1, b_1 \in P_{s_1}$ and $a_2, b_2 \in P_{s_2}$ and weights $\gamma_1, \gamma_2 \in [0, 1]$, at least one in $(0, 1)$, with

$$
\gamma_k (\pi_{a_k}, v_{a_k}) + (1 - \gamma_k)(\pi_{b_k}, v_{b_k}) = x
$$

for $k = 1, 2$. For small $\varepsilon > 0$, move mass $\varepsilon \gamma_1$ of $a_1$ and $\varepsilon (1 - \gamma_1)$ of $b_1$ from $s_1$ to $s_2$, and mass $\varepsilon \gamma_2$ of $a_2$ and $\varepsilon (1 - \gamma_2)$ of $b_2$ from $s_2$ to $s_1$. Each signal gives up and receives mass $\varepsilon$ with mean $x$, so its total probability and posterior payoffs are unchanged, and the new rule is also profit-maximizing. But the pool of the signal that received the pair with weight in $(0, 1)$ now contains four prospects whose payoffs span two different lines, which contradicts the collinearity of pooled prospects.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)
- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)

## Proof depends on

- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, the definition of the pooling segment and Lemma 4 with its proof. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
