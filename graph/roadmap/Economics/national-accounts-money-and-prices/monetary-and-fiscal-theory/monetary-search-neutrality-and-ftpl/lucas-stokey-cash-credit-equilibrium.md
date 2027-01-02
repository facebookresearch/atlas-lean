# Lucas-Stokey cash-credit equilibrium

In the stochastic cash-credit economy, equilibria with a binding cash-in-advance constraint are exactly the solutions of a functional equation for cash-good consumption whose induced nominal interest rate is nonnegative, and the rate prices the cash-credit wedge.

**Setting.** The [cash-credit goods economy](cash-credit-goods-economy.md) with finite Markov state $s$, transition matrix $Q$, output $y(s)>0$, money growth factor $\omega(s)>0$, and $U$ strictly increasing, strictly concave, $C^2$, with $U_{12}\ge0$ and $U_2(c_1,c_2)\to\infty$ as $c_2\downarrow0$. Write $U_j(s)$ for $U_j(c_1(s),y(s)-c_1(s))$.

**Theorem (Lucas and Stokey 1987).**

1. In any recursive equilibrium in which the cash-in-advance constraint binds, $c_1:S\to(0,\infty)$ with $c_1(s)<y(s)$ satisfies

    $$
    U_2(s)\,c_1(s)=\beta\sum_{s'}Q(s,s')\,\frac{U_1(s')\,c_1(s')}{\omega(s')},
    $$

    and the nominal rate satisfies $1+i(s)=U_1(s)/U_2(s)\ge1$.
2. Conversely, any solution with $U_1(s)\ge U_2(s)$ for all $s$ defines an equilibrium, with price level $P(s)=\tilde M/c_1(s)$ proportional to post-transfer money $\tilde M$.
3. On admissible compact interior intervals $I_s$ on which $A_s(c)=cU_2(c,y(s)-c)$ is strictly increasing, put $B_s(c)=cU_1(c,y(s)-c)$ and $J_s=A_s(I_s)$. If the transformed map $z_s\mapsto\beta\sum_{s'}Q(s,s')B_{s'}(A_{s'}^{-1}(z_{s'}))/\omega(s')$ maps the product of $J_s$ into itself and $\beta\max_s\sum_{s'}Q(s,s')\operatorname{Lip}(B_{s'}\circ A_{s'}^{-1})/\omega(s')<1$, the equation has a unique solution in these intervals by the sup-norm contraction theorem.

## Expansion

- The money Euler equation for credit purchases is $U_2(t)/P_t=\beta\,\mathbb{E}_t[U_1(t+1)/P_{t+1}]$; bond pricing gives $1+i=U_1/U_2$.
- Substituting the binding constraint $P_tc_{1t}=\tilde M_t$ and $\tilde M_{t+1}=\omega_{t+1}\tilde M_t$ yields the functional equation.
- With $U_{12}\ge0$, $c\mapsto cU_2(c,y-c)$ has the derivative $U_2+c\,(U_{21}-U_{22})>0$ and is strictly increasing, so the right side determines $c_1(s)$ state by state.
- On the intervals of part 3 the triangle inequality and the bound on the weighted sums give a strict contraction in the sup norm. The functions $B_s\circ A_s^{-1}$ need not be monotone for this. If they are increasing, one can continue them as constants beyond the intervals, and Blackwell's conditions give the contraction as well.

## Depends on

- [Cash-credit goods economy](cash-credit-goods-economy.md)

## Proof depends on

- [Blackwell sufficient conditions for a contraction](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/recursive-dynamic-programming/blackwell-sufficiency-conditions-for-contraction.md)

## Sources

- Robert E. Lucas Jr. and Nancy L. Stokey, Money and interest in a cash-in-advance economy, Econometrica 55(3), 491-513, 1987: [doi:10.2307/1913597](https://doi.org/10.2307/1913597)
