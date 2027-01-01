# Maximum differentiation with quadratic transport costs

With quadratic transport costs every price subgame of the Hotelling game has a unique equilibrium, and the strategic effect of softer price competition dominates: in the location-then-price game the firms locate at the two ends of the city.

**Setting.** Consider the Hotelling linear city with quadratic transport $\tau(d)=td^2$, $t>0$, constant marginal cost $c\ge 0$, and locations constrained to $[0,1]$, written $x_1=a\le x_2=1-b$; in the location stage firm 1 chooses $a$ and firm 2 chooses $b$, in pure strategies, subject to this order.

**Theorem (d'Aspremont, Gabszewicz and Thisse 1979).** If $a+b<1$, the price subgame has the unique equilibrium

$$
p_1^*=c+t(1-a-b)\Big(1+\frac{a-b}{3}\Big),\qquad p_2^*=c+t(1-a-b)\Big(1+\frac{b-a}{3}\Big),
$$

with profits $\pi_1^*=\frac{t}{18}(1-a-b)(3+a-b)^2$ and $\pi_2^*=\frac{t}{18}(1-a-b)(3+b-a)^2$; if $a+b=1$ both prices equal $c$. The location-then-price game has, up to relabeling the firms, the unique subgame-perfect equilibrium with pure location choices and pure prices in every price subgame, $a=b=0$, with prices $c+t$ and profits $t/2$ each.

**Proof.** For $a+b<1$ the indifferent consumer is

$$
\hat x=a+\frac{1-a-b}{2}+\frac{p_2-p_1}{2t(1-a-b)},
$$

so demands are linear in prices while $\hat x\in[0,1]$, and each profit is strictly concave in own price there. Solving the first-order conditions gives $p_1^*,p_2^*$, at which $\hat x\in(0,1)$; corner deviations are unprofitable by concavity, giving uniqueness. Differentiating,

$$
\frac{\partial\pi_1^*}{\partial a}=\frac{t}{18}(3+a-b)(-1-3a-b)<0,
$$

and symmetrically $\partial\pi_2^*/\partial b<0$, so each firm moves to its endpoint. Coinciding locations give zero profit, which is dominated. Hence $a=b=0$, $p_1^*=p_2^*=c+t$, and $\pi_k^*=t/2$.

## Depends on

- [Hotelling linear city](hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city](hotelling-linear-city-model.md)

## Sources

- [d'Aspremont, Gabszewicz and Thisse (1979), On Hotelling's Stability in Competition, Econometrica 47](https://doi.org/10.2307/1911955)
