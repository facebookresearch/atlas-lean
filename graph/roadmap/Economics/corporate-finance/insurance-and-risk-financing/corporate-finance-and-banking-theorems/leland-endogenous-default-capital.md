# Leland optimal capital structure with endogenous default

With firm value following geometric Brownian motion and perpetual debt, equityholders default at an explicit boundary, and the tax benefit of debt against bankruptcy cost yields a closed-form optimal coupon.

**Setting.** Under the pricing measure the unlevered asset value satisfies $dV_t=rV_t\,dt+\sigma V_t\,dW_t$ with $r>0$, $\sigma>0$. Perpetual debt pays coupon $C>0$ while the firm is solvent; coupons are tax deductible at rate $\tau\in(0,1)$; at bankruptcy a fraction $\alpha\in[0,1]$ of assets is lost. Equityholders choose a default boundary $V_B<V_0$. Put $X=2r/\sigma^2$.

**Theorem (Leland 1994).** For $V>V_B$ the debt value and the total levered firm value are

$$
D(V)=\frac{C}{r}+\Big[(1-\alpha)V_B-\frac{C}{r}\Big]\Big(\frac{V}{V_B}\Big)^{-X},\qquad v(V)=V+\frac{\tau C}{r}\Big[1-\Big(\frac{V}{V_B}\Big)^{-X}\Big]-\alpha V_B\Big(\frac{V}{V_B}\Big)^{-X},
$$

and equity equals $v-D$. The equity-maximizing boundary, characterized by smooth pasting, is

$$
V_B^*=\frac{(1-\tau)C}{r+\sigma^2/2}.
$$

This is an interior optimum only for $V_B^*<V_0$, that is, $kC<V_0$ with $k$ as below. For larger coupons default is immediate and is handled separately.

With $V_B=V_B^*$, the continuation-region firm value $v(V_0)$ is strictly concave for $0<C<V_0/k$ and is maximized on that interval at

$$
C^*=\frac{V_0}{k}\left[\frac{\tau}{(1+X)\tau+\alpha(1-\tau)X}\right]^{1/X},\qquad k=\frac{1-\tau}{r+\sigma^2/2},
$$

for which $V_B^*<V_0$.

## Expansion

- Solve the time-homogeneous pricing ODE for claims paying a constant flow while solvent, using that the value of one unit at the first hitting time of $V_B$ is $(V/V_B)^{-X}$.
- Assemble debt, tax-shield and bankruptcy-cost values and maximize equity over $V_B$; the smooth-pasting condition gives $V_B^*$.
- Substitute $V_B^*=kC$ into $v(V_0)$, differentiate in $C$ and use concavity of $-C^{1+X}$ to obtain the unique optimal coupon.

## Depends on

None.

## Proof depends on

None.

## Sources

- [H. E. Leland, Corporate Debt Value, Bond Covenants, and Optimal Capital Structure, Journal of Finance 49 (1994) 1213–1252](https://doi.org/10.1111/j.1540-6261.1994.tb02452.x)
