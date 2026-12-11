# Causal impulse response of a scalar differential equation

Let $L=a_n D^n+\cdots+a_1D+a_0$ be a scalar constant-coefficient differential operator, with $n\ge1$ and $a_n\ne0$. The causal impulse response is the output $h$ at rest before time zero when the input in $Lh=f$ is a unit impulse at zero. Thus $h$ vanishes for $t<0$, and

$$Lh=\delta_0.$$

This equality is for generalized functions: the right-hand side acts on a smooth compactly supported test function $\varphi$ by $\langle\delta_0,\varphi\rangle=\varphi(0)$. The zero initial data are taken before the impulse, not as a requirement that all the right derivatives vanish after it.

## Depends on

- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): here the time domain for testing is the whole real line, including zero.

## Related topics

- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md): the derivatives in $Lh$ are distributional, so a jump can contribute at $t=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.4.2, p. 314 (action of a point impulse), and §6.4.3, pp. 315–316 (definition, initial-data convention in Remark 6.4.2, and constant-coefficient equations).
