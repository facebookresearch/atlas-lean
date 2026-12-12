# Kydland-Prescott time inconsistency of optimal plans

When current private decisions respond to expected future policy, the optimal plan chosen at the start is generally not time consistent, and the time-consistent policy, which ignores that effect, yields strictly lower social welfare.

**Setting.** Two periods. Policies $\pi_1,\pi_2\in\mathbb{R}$; private decisions $x_1=X_1(\pi_1,\pi_2)$ and $x_2=X_2(x_1,\pi_1,\pi_2)$; social welfare $S(x_1,x_2,\pi_1,\pi_2)$, with $S,X_1,X_2$ continuously differentiable. Write $W(\pi_1,\pi_2)$ for welfare along private responses. A plan is *optimal* if it maximizes $W$; it is *time consistent* if $\pi_2$ maximizes $S(x_1,X_2(x_1,\pi_1,\pi_2),\pi_1,\pi_2)$ over $\pi_2$ taking $(x_1,\pi_1)$ as given.

**Theorem (Kydland and Prescott 1977).** Suppose $W$ has a unique maximizer $(\pi_1^*,\pi_2^*)$, interior, and at it

$$
\left(\frac{\partial S}{\partial x_1}+\frac{\partial S}{\partial x_2}\frac{\partial X_2}{\partial x_1}\right)\frac{\partial X_1}{\partial \pi_2}\neq0 .
$$

Then the optimal plan is not time consistent, and every time-consistent plan yields welfare strictly below $W(\pi_1^*,\pi_2^*)$. In the [natural-rate policy game](natural-rate-monetary-policy-game.md) commitment gives mean inflation $0$ while discretion gives mean inflation $\lambda ak>0$ with the same output, so expected loss is higher by $\frac{1}{2}(\lambda ak)^2$.

**Proof sketch.** The optimum satisfies $\partial W/\partial\pi_2=0$, which is the time-consistency condition plus the displayed term; that term is nonzero, so the consistency first-order condition fails at the optimum. A time-consistent plan therefore differs from the unique maximizer of $W$ and gives strictly lower welfare.

## Depends on

- [Natural-rate monetary policy game](natural-rate-monetary-policy-game.md)

## Proof depends on

None.

## Sources

- Finn E. Kydland and Edward C. Prescott, Rules rather than discretion: the inconsistency of optimal plans, Journal of Political Economy 85(3), 473-491, 1977: [doi:10.1086/260580](https://doi.org/10.1086/260580)
