# The Samuelson rule holds with quasilinear separable utility

Under the hypotheses of [the marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md), suppose that
utility has the form $u(c, l, G, n) = c - v(l) + \Gamma(G)$ with $v' > 0$, $v'' > 0$, $\Gamma' > 0$ and $\Gamma'' \le 0$, so that
$\Gamma'(G) = u_G > 0$ and every worker's labor supply is determined by $v'(l(n)) = (1 - t)\,n$, the first-order condition $u_c(1 - t)n + u_l = 0$. Labor supply then has no income effect ($\partial l/\partial g = 0$), so this page does not assume that leisure is a normal good. Then the public good is provided according to the first-best Samuelson rule

$$N\,\Gamma'(G) = N \int \frac{u_G}{u_c}\,dF = p .$$

Proof: since $v'' > 0$, $v'$ is strictly increasing, so the condition $v'(l(n)) = (1 - t)\,n$ determines $l(n)$ from $t$ and $n$ alone, so the partial maps of
labor supply in $g$ and in $G$ are constant and $\partial l/\partial g = \partial l/\partial G = 0$. Hence the compensated response

$$\partial l^c/\partial G = \partial l/\partial G - m\,\partial l/\partial g$$

is $0$, so $\varepsilon^c_{lG} = 0$ and $\bar\varepsilon^c_{lG} = 0$. The marginal willingness to pay is
$m(n) = u_G/u_c = \Gamma'(G)$ for every $n$, so

$$\mathrm{cov}[\alpha, m] = \Gamma'(G)\big(\int \alpha\,dF - \int \alpha\,dF\big) = 0$$

and $\xi_G = 0$. Conclusion 3 of the
marginal cost of public funds page then reads $N \int m\,dF = p$, and $\int m\,dF = \Gamma'(G)$ because $F$ is a probability distribution.

## Depends on

- [The marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md)

## Proof depends on

- [The marginal cost of public funds is one at an optimal linear income tax](marginal-cost-of-public-funds-is-one-at-an-optimal-linear-income-tax.md)

## Sources

- Bas Jacobs, "The marginal cost of public funds is one at the optimal tax system", *International Tax and Public Finance* 25(4) (2018), 883–912, <https://doi.org/10.1007/s10797-017-9481-0>, Section 3.1, Proposition 3 (equation (26)) and its proof, with the consumption tax normalized to zero. The source's Proposition 3 uses preferences without income effects (so leisure is not assumed to be a strictly normal good); the proof uses $v'' > 0$ only through $v'$ strictly increasing and does not use $\Gamma'' \le 0$.
