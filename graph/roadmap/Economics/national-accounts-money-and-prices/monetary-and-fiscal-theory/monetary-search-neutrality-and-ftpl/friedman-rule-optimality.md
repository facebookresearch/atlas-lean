# Optimality of the Friedman rule

With lump-sum taxes and costless money creation, the best steady state of a representative-agent monetary economy sets the nominal interest rate to zero, so prices fall at the rate of time preference and the wedge between cash and credit goods disappears.

**Setting.** Consider the deterministic steady states of the [cash-credit goods economy](cash-credit-goods-economy.md) with constant output $y>0$, constant money growth factor $\omega>0$ financed by lump-sum transfers or taxes, and $U$ strictly increasing, strictly concave, $C^2$, and the ratio $c\mapsto U_1(c,y-c)/U_2(c,y-c)$ strictly decreasing on $(0,y)$ with endpoint limits $+\infty$ and $0$. Impose the household solvency condition from the model definition; at $i=0$ the cash constraint may be slack without changing the allocation.

**Theorem (Friedman 1969).** In a steady state, $1+i=\omega/\beta$ and $P_{t+1}/P_t=\omega$. A monetary steady state exists iff $i\ge0$, i.e. $\omega\ge\beta$, and then $c_1=c_1(i)\in(0,y)$ is the unique solution of

$$
\frac{U_1(c_1,y-c_1)}{U_2(c_1,y-c_1)}=1+i .
$$

Steady-state utility $U(c_1(i),y-c_1(i))$ is uniquely maximized over $i\ge0$ at $i=0$, i.e. at deflation $P_{t+1}/P_t=\beta$, where $U_1=U_2$ and the allocation solves $\max_{c}U(c,y-c)$.

**Proof sketch.** Bond and money Euler equations give $1+i=U_1/U_2$ and $1+i=\omega/\beta$; $U_1<U_2$ would mean $i<0$ and make bonds dominated by money, so $i\ge0$. The map $c\mapsto U(c,y-c)$ is strictly concave with unique maximizer where $U_1=U_2$, which is attained only when $i=0$.

## Depends on

- [Cash-credit goods economy](cash-credit-goods-economy.md)

## Proof depends on

None.

## Sources

- Milton Friedman, The optimum quantity of money, in The Optimum Quantity of Money and Other Essays, Aldine, Chicago, 1-50, 1969; record of a contemporary review of the volume in L'Actualite economique 46, 1970: [doi:10.7202/1003887ar](https://doi.org/10.7202/1003887ar)
- Framework: Robert E. Lucas Jr. and Nancy L. Stokey, Money and interest in a cash-in-advance economy, Econometrica 55(3), 491-513, 1987: [doi:10.2307/1913597](https://doi.org/10.2307/1913597)
