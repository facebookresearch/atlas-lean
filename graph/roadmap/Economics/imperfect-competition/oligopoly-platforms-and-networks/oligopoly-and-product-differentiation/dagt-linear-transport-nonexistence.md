# d'Aspremont-Gabszewicz-Thisse nonexistence with linear transport

With linear transport costs, Hotelling's price game has a pure equilibrium only when the firms are far enough apart. In particular, firms located symmetrically inside the middle half of the city have no price equilibrium, so Hotelling's principle of minimum differentiation fails.

**Setting.** Consider the Hotelling linear city with linear transport $\tau(d)=td$, $t>0$, constant marginal cost $c\ge 0$, and locations $x_1=a$, $x_2=1-b$ with $a,b\ge 0$ and $a+b<1$.

**Theorem (d'Aspremont, Gabszewicz and Thisse 1979).** The price game has a pure-strategy price equilibrium if and only if

$$
\Big(1+\frac{a-b}{3}\Big)^2\ge\frac{4}{3}(a+2b)\quad\text{and}\quad\Big(1+\frac{b-a}{3}\Big)^2\ge\frac{4}{3}(b+2a).
$$

When these hold, the prices

$$
p_1^*=c+t\Big(1+\frac{a-b}{3}\Big),\qquad p_2^*=c+t\Big(1-\frac{a-b}{3}\Big)
$$

form a price equilibrium. For symmetric locations $a=b$, an equilibrium exists if and only if $a\le\frac14$.

## Expansion

- Compute each firm's demand: it is continuous and linear in own price on an interior region. When a firm undercuts the rival's price by exactly $t(1-a-b)$, the consumers beyond the rival are indifferent; when it undercuts by more, it captures the whole market. So demand jumps there only if there is a positive mass beyond the rival, $b$ for firm 1 and $a$ for firm 2.
- On the interior region the first-order conditions give $(p_1^*,p_2^*)$.
- This interior candidate is an equilibrium iff neither firm gains by undercutting to take the whole market; writing out the undercutting payoff yields exactly the two displayed inequalities.
- Show any equilibrium must lie in the interior region, so failure of either inequality rules out all pure equilibria.

## Depends on

- [Hotelling linear city](hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city](hotelling-linear-city-model.md)

## Sources

- [d'Aspremont, Gabszewicz and Thisse (1979), On Hotelling's Stability in Competition, Econometrica 47](https://doi.org/10.2307/1911955)
