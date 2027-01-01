# Chari-Christiano-Kehoe Friedman rule with distorting taxes

Even when government spending must be financed with distorting taxes, the Ramsey plan sets the nominal interest rate to zero from date $1$ on when preferences are homothetic in the cash and credit goods and weakly separable from leisure, by a uniform-commodity-taxation argument.

**Setting.** A labor-leisure [cash-credit goods economy](cash-credit-goods-economy.md): utility $\mathbb{E}_0\sum_t\beta^tU(c_{1t},c_{2t},\ell_t)$, $\beta\in(0,1)$, technology $c_{1t}+c_{2t}+g_t=1-\ell_t$ with exogenous Markov $g_t$, a proportional labor tax, money creation, and state-contingent nominal debt; $U$ is strictly increasing, strictly concave, $C^2$, and Ramsey allocations are interior. The Ramsey planner chooses policy from date $0$ given initial nominal claims.

**Theorem (Chari, Christiano and Kehoe 1996).** If

$$
U(c_1,c_2,\ell)=V\big(W(c_1,c_2),\ell\big)
$$

with $W$ homothetic, then the Ramsey allocation satisfies $U_1=U_2$ at every date-state with $t\ge1$, so $i_t=0$ there: the Friedman rule is optimal. Analogous conditions give the same conclusion in money-in-utility and shopping-time economies.

## Expansion

- Reduce competitive equilibria to allocations satisfying feasibility and one implementability constraint, with the nominal rate acting as a tax on $c_1$ relative to $c_2$.
- Write the Ramsey first-order conditions for $c_1,c_2$ from $t\ge1$; the consumption part of the implementability term is $c_1U_1+c_2U_2$. Write $W=\phi(h)$ with $h$ homogeneous of degree one; this part equals $V_1\big(\phi(h),\ell\big)\phi'(h)\,h$, so for given $\ell$ it depends on $(c_1,c_2)$ only through $h(c_1,c_2)$.
- Homotheticity and weak separability make the ratio of these first-order conditions equal $U_1/U_2=1$, the uniform-taxation conclusion.

## Depends on

- [Cash-credit goods economy](cash-credit-goods-economy.md)
- [Optimality of the Friedman rule](friedman-rule-optimality.md)

## Proof depends on

None.

## Sources

- V. V. Chari, Lawrence J. Christiano and Patrick J. Kehoe, Optimality of the Friedman rule in economies with distorting taxes, Journal of Monetary Economics 37(2), 203-223, 1996; NBER working paper version (1993): [doi:10.3386/w4443](https://doi.org/10.3386/w4443)
