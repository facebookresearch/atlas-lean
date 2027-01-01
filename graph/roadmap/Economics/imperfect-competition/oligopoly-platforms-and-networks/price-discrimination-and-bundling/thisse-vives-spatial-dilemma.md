# Thisse-Vives spatial price discrimination dilemma

When Hotelling duopolists choose between uniform mill pricing and spatial price discrimination, discrimination is a dominant policy, yet mutual discrimination leaves both firms worse off than mutual mill pricing: a prisoner's dilemma.

**Setting.** Take the Hotelling linear city with firm $A$ at $0$, firm $B$ at $1$, linear transport $t>0$, zero marginal cost, and inelastic unit demand. A mill-pricing firm charges one price at the plant and the consumer pays transport; a discriminating firm quotes a delivered price $P_k(x)$ for each location. In stage 1 firms choose policies; in stage 2 they set prices, simultaneously if both use the same policy, and with the mill pricer moving first and the discriminator responding if policies differ. When both firms use the same policy, ties go to the lower delivered-cost firm (arbitrarily at equal costs); when policies differ, ties go to the discriminator, and the price subgames exclude offers below the offering firm's delivered marginal cost.

**Theorem (Thisse and Vives 1988).** Stage-2 profits are

$$
\pi^{MM}=\frac t2,\qquad \pi^{DD}=\frac t4,\qquad \pi_D^{DM}=\frac{9t}{16},\qquad \pi_M^{DM}=\frac t8,
$$

for mutual mill pricing, mutual discrimination, and the discriminator and the mill pricer when policies differ. Hence discrimination is strictly dominant in stage 1, the unique equilibrium is mutual discrimination, and both firms earn $t/4<t/2$.

**Proof.** Mutual mill pricing gives the Hotelling prices $t$ and profits $t/2$. Under mutual discrimination, Bertrand competition at each $x$ gives the nearer firm the sale at the rival's delivered cost, so firm $A$ earns $\int_0^{1/2}t(1-2x)\,dx=t/4$. If $B$ sets mill price $p_B$ and $A$ discriminates, $A$ serves every $x$ with $tx\le p_B+t(1-x)$ at delivered price $p_B+t(1-x)$, winning the tie (otherwise it would have no best response at the locations where its own delivered cost is below $B$'s delivered price), leaving $B$ the mass $\max\{0,(1-p_B/t)/2\}$; on $0\le p_B\le t$, $B$ maximizes $p_B(1-p_B/t)/2$ at $p_B=t/2$, earning $t/8$, and $A$ earns

$$
\int_0^{3/4}\Big(\frac{3t}{2}-2tx\Big)\,dx=\frac{9t}{16}.
$$

Since $9t/16>t/2$ and $t/4>t/8$, discrimination is dominant.

## Depends on

- [Hotelling linear city](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Sources

- Thisse and Vives (1988), On the Strategic Choice of Spatial Price Policy, American Economic Review 78(1).
- [Price discrimination in spatial competitive markets, European Economic Review 32 (1988)](https://doi.org/10.1016/0014-2921(88)90205-x)
