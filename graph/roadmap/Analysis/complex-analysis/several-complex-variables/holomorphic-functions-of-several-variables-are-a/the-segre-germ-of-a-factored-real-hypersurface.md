# The Segre germ of a factored real hypersurface

In coordinates $(z,w)\in\mathbb C^{n-1}\times\mathbb C$ near the origin, let the real-analytic hypersurface $M$ have equation

$$\operatorname{Im}w=(\operatorname{Re}w)\rho(z,\bar z,\operatorname{Re}w),\qquad \rho(0,0,0)=0,$$

where $\rho$ is real-valued and real-analytic. Then $M$ contains the complex hypersurface $w=0$, and its Segre variety at the origin is exactly that hypersurface as a germ. Here the Segre germ is obtained by complexifying the defining equation in independent barred variables, setting those variables to zero, and taking the germ of the resulting zero set at the origin.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): in the real coordinates $(\operatorname{Re}z,\operatorname{Im}z,\operatorname{Re}w)$ the coefficient is locally given by a convergent real power series. Smoothness alone is not the hypothesis.
- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): a germ records the holomorphic function only up to agreement on a neighborhood.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): the conclusion identifies the local zero set of the specialized equation, not its global zero set.

## Proof depends on

- [Comap](../rings-of-convergent-power-series/comap.md): once the holomorphic complexification $R(z,\zeta,\tau)$ of $\rho$ is available, compose its germ with the complex-linear map $(z,w)\mapsto(z,0,w/2)$. Freezing the independent variables corresponding to $\bar z,\bar w$ at zero gives $w/(2i)=(w/2)R(z,0,w/2)$.
- [Is Unit iff eval At Zero ne zero](../rings-of-convergent-power-series/is-unit-iff-eval-at-zero-ne-zero.md): after multiplying by two, the left side minus the right side factors as $w(1/i-R(z,0,w/2))$. The second factor has value $1/i$ at the origin, so it is a unit there. The zero set germ is consequently $w=0$, which already satisfies the real equation.
- [Local complexification in independent conjugate coordinates](local-complexification-in-independent-conjugate-coordinates.md): apply the theorem on $\mathbb C^n$ to $f(z,w)=\rho(z,\bar z,\operatorname{Re}w)$, obtaining its unique holomorphic complexification germ $\widetilde R(z,w,\zeta,\eta)$, where $\zeta$ and $\eta$ are independent coordinates corresponding to $\bar z$ and $\bar w$. Define $R(z,\zeta,\tau)=\widetilde R(z,\tau,\zeta,\tau)$. For real $t$ near zero, $R(z,\bar z,t)=f(z,t)=\rho(z,\bar z,t)$; in particular, $R(0,0,0)=0$. Since $R(z,\zeta,(w+\eta)/2)$ restricts to $f(z,w)$ on $(\zeta,\eta)=(\bar z,\bar w)$, uniqueness identifies it with $\widetilde R$. On the same diagonal, $\frac{w-\eta}{2i}-\frac{w+\eta}{2}R(z,\zeta,(w+\eta)/2)$ restricts to the real defining function $\operatorname{Im}w-(\operatorname{Re}w)f(z,w)$, so it is that function’s unique holomorphic complexification, as used in §6.8, Example 6.8.3, pp. 199–200.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=199), v4.5 (December 9, 2026), §6.8, Example 6.8.3, pp. 199–200, including the [specialization at the origin on p. 200](https://www.jirka.org/scv/scv.pdf#page=200); the local complexification, Segre representative and germ convention are described on [pp. 198–199](https://www.jirka.org/scv/scv.pdf#page=198).
