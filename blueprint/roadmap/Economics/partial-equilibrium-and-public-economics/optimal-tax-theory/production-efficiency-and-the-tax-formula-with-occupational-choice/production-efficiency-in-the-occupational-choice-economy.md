# Production efficiency in the occupational choice economy

In the [occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md), assume Assumption 1 and that consumption bundles are nonnegative, and let
$q^* \gg 0$ maximize $V(q)$ over the vectors $q \gg 0$ with $g(X(q) + E) \le 0$. Suppose that

1. there are a price component $k$, a sign $\sigma \in \{-1, 1\}$ and $s_0 > 0$ such that $V(q^* + \sigma s\, e_k) > V(q^*)$ for every $s \in (0, s_0)$, where $e_k$
   is the $k$th unit vector;
2. for every $q'$ in some neighborhood of $q^*$, the map $n \mapsto x^n(q')$ is $\mu$-measurable;
3. $g$ is differentiable at $X(q^*) + E$, as the producer prices $p = Dg(X(q^*) + E)$ of the model require.

Then $g(X(q^*) + E) = 0$: the optimal aggregate demand lies on the production possibility frontier.

Proof: by [the continuity of aggregate demand](aggregate-demand-is-continuous-in-the-occupational-choice-economy.md), $X$ is continuous at
$q^*$, and $g$ is continuous at $X(q^*) + E$ because $g(Y) - g(Y^*) = Dg(Y^*)(Y - Y^*) + o(\|Y - Y^*\|)$ there. Suppose $g(X(q^*) + E) < 0$. Then
$s \mapsto g(X(q^* + \sigma s\, e_k) + E)$ is continuous at $s = 0$ and so negative for every small $s > 0$; for such $s < s_0$, also $q^* + \sigma s\, e_k \gg 0$, so
$q^* + \sigma s\, e_k$ is feasible with $V(q^* + \sigma s\, e_k) > V(q^*)$, contradicting the maximality of $q^*$. Hence $g(X(q^*) + E) = 0$.

## Depends on

- [The occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Aggregate demand is continuous in the occupational choice economy](aggregate-demand-is-continuous-in-the-occupational-choice-economy.md)

## Sources

- Emmanuel Saez, "Direct or indirect tax instruments for redistribution: short-run versus long-run", *Journal of Public Economics* 88(3–4) (2004), 503–518, <https://doi.org/10.1016/S0047-2727(02)00222-0>, Section 3.2.1, Proposition 1 and its proof, with the standing assumption stated before Assumption 1 that $V$ is strictly
  increasing or decreasing in at least one price component around the optimum (hypothesis 1).
