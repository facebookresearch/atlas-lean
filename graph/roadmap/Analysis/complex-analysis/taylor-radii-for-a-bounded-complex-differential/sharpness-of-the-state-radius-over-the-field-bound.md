# Sharpness of the state radius divided by the field bound

Fix $M,\delta>0$. Even for a scalar holomorphic differential equation independent of complex time, with $w(0)=0$ and a right-hand side of supremum norm $M$ on $|w|<\delta$, no radius $R>\delta/M$ is guaranteed for the Taylor series of the solution germ at zero.

Indeed the root fields indexed by integers $m\ge3$ have Taylor radii

$$a_m=\frac{m}{m-1}\,2^{1/m}\,\frac{\delta}{M}\ \longrightarrow\ \frac{\delta}{M}.$$

Thus for every such $R$ some member has Taylor radius strictly below $R$. This is a limiting obstruction; it does not require an example whose radius equals $\delta/M$.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Holomorphic Germs](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs.md)
- [Taylor Series](../several-complex-variables/rings-of-convergent-power-series/taylor-series.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Size of the root field on the open disc](size-of-the-root-field-on-the-open-disc.md)
- [A branch point fixes the Taylor radius](a-branch-point-fixes-the-taylor-radius.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $2^{1/m}=\exp((\log 2)/m)$ tends to one.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=124), AMS Graduate Studies in Mathematics 140, §4.1, printed p. 113, the introduction and conclusion of the sharpness example immediately after Theorem 4.1, (4.9), including $a_m\to\delta/M$.
