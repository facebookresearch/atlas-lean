# The Segre germ of a factored real hypersurface

In coordinates $(z,w)\in\mathbb C^{n-1}\times\mathbb C$ near the origin, let the real-analytic hypersurface $M$ have equation

$$\operatorname{Im}w=(\operatorname{Re}w)\rho(z,\bar z,\operatorname{Re}w),\qquad \rho(0,0,0)=0,$$

where $\rho$ is real-valued and real-analytic. Then $M$ contains the complex hypersurface $w=0$, and its Segre variety at the origin is exactly that hypersurface as a germ. Here the Segre germ is obtained by complexifying the defining equation in independent barred variables, setting those variables to zero, and taking the germ of the resulting zero set at the origin.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use real-analytic regularity, not just smoothness: the defining function has a convergent power series near the origin.
- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): a germ records the holomorphic function only up to agreement on a neighborhood.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): the conclusion identifies the local zero set of the specialized equation, not its global zero set.

## Proof depends on

- [Analytic Rep](../rings-of-convergent-power-series/analytic-rep.md): in the convergent complexified equation, substitute $\bar z=0$ and $\bar w=0$ as independent variables. The equation becomes $w/(2i)=(w/2)\rho(z,0,w/2)$, where $\rho$ now denotes its complexification.
- [Is Unit iff eval At Zero ne zero](../rings-of-convergent-power-series/is-unit-iff-eval-at-zero-ne-zero.md): after multiplying by two, the left side minus the right side factors as $w(1/i-\rho(z,0,w/2))$. The second factor has value $1/i$ at the origin, so it is a unit there. The zero set germ is consequently $w=0$, which already satisfies the real equation.

## Expansion

Attach the local holomorphic complexification of the real-analytic coefficient in independent variables, as used in the Segre construction on pp. 198–199 (Proposition 3.1.5, pp. 106–107).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=199), v4.5 (December 9, 2026), §6.8, Example 6.8.3, pp. 199–200, including the [specialization at the origin on p. 200](https://www.jirka.org/scv/scv.pdf#page=200); the local complexification, Segre representative and germ convention are described on [pp. 198–199](https://www.jirka.org/scv/scv.pdf#page=198).
