# Under exponential-linear damages the carbon price grows with output

Consider the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md) with the damage factor $\exp(-\gamma T)$ in place of $\exp(-\gamma T^2/2)$, so that, with $T = \zeta S$,

$$
\hat q(\hat k, E, S) = f(\hat k)\, \exp\!\Big(-\gamma\zeta S + \phi E - \frac{\varphi}{2}E^2\Big),
$$

and take the Hamiltonian, the first-order conditions, (BG), $a = \rho - n + (\eta - 1)\tilde g$, aggregate output $Q = e^{(n+g)t}\hat q$ and the carbon price $p = \partial Q/\partial E = Q(\phi - \varphi E)$ exactly as there and on [the optimal carbon price](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md).

**Theorem.** On $[0, \infty)$, under the first-order conditions and (BG), suppose $a > 0$, $E$ is differentiable on $\mathbb{R}$ and $E$ is bounded on $[0, \infty)$. Then for all $t \ge 0$,

$$
\phi - \varphi E(t) = \frac{\zeta\gamma}{a}, \qquad p(t) = Q(t)\,\frac{\zeta\gamma}{a} = Q(0)\,\frac{\zeta\gamma}{a}\, e^{(\tilde g + n)t},
$$

so emissions are constant and the carbon price grows at the rate $\tilde g + n$ of aggregate output.

**Proof.** As on the model page, the first-order conditions give $\lambda_S = \hat c^{-\eta}\hat q(\phi - \varphi E)$. Since now $\partial\hat q/\partial S = -\gamma\zeta\hat q$, they also give $\dot\lambda_S = r\lambda_S - \hat c^{-\eta}\hat q\gamma\zeta$. The computation of part 2 there, with $\gamma\zeta$ in place of $\gamma\zeta^2 S$, gives $-\varphi\dot E = a(\phi - \varphi E) - \gamma\zeta$ under (BG). So $u = \phi - \varphi E - \zeta\gamma/a$ satisfies $\dot u = au$. Then $u(t)e^{-at}$ has zero derivative on $(0, \infty)$. By the [mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md) on each $[s, t] \subset [0, \infty)$, $u(t)e^{-at}$ is constant, so $u(t) = u(0)e^{at}$ for $t \ge 0$. Since $E$, and hence $u$, is bounded on $[0, \infty)$ and $a > 0$, $u(0) = 0$. The formula for $p$ follows from part 1 of the carbon-price page.

This is the source's Corollary 2. Its proof integrates the marginal damage share $\zeta\gamma$ against the discount factor $e^{-a(\tau - t)}$ over $[t, \infty)$, and boundedness of $E$ is the condition under which that integral representation holds.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)
- [The optimal carbon price grows faster than output and converges to its growth rate](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Corollary 2 and its proof, printed p. 120.
