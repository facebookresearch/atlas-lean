# Balanced growth with a Pareto productivity distribution

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md) with the
[CRRA utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md) $u(Y) = Y^{1-\gamma}/(1 - \gamma)$, $\gamma \ge 0$, $\gamma \ne 1$
(on this range it is increasing and concave), suppose $F_0(z) = 1 - (m_0/z)^\alpha$ on $[m_0, \infty)$ with $m_0 > 0$, $\alpha > 1$ and

$$\frac{\alpha - 1}{\alpha} < \beta < \min\Bigl\{\Bigl(\frac{\alpha}{\alpha - 1}\Bigr)^{(\gamma - 1)/\alpha},\ 1\Bigr\}.$$

Then a balanced-growth competitive equilibrium exists in which:

1. the growth factor is

    $$g = \bigl(\beta\alpha/(\alpha - 1)\bigr)^{1/(\gamma - 1 + \alpha)} > 1 ;$$

2. the reservation productivity grows geometrically, $m_{t+1} = g m_t$;
3. the interest rate is $r = g^\gamma/\beta - 1$;
4. the mass of imitating firms is constant, $S_t = 1 - g^{-\alpha}$;
5. output is $Y_t = [\alpha/(\alpha - 1)]\,g^{1-\alpha} m_t$;
6. the value function $V_t$ is piecewise linear in $z$: with $W = g/(1 - g/(1 + r))$, for $s \in \mathbb N$ and $z \in [m_0g^{t+s}, m_0g^{t+s+1})$,

    $$V_t(z) = \frac{1 + r}{r}\Bigl(1 - \frac{1}{(1 + r)^s}\Bigr)z + \frac{m_0g^{t+s}W}{(1 + r)^s},$$

    and $V_t(z) = m_0g^tW$ for $z \le m_0g^t$.

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)
- [CRRA (isoelastic) utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section II.E, Proposition 1 and its proof, equations (7)–(10);
    - Proposition 5 (uniqueness of the Pareto shape) and Appendix C.
