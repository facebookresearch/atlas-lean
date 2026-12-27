# Logarithmic companion of the square-root exponential solution

For $4x^2y''-4x^2y'+(1-2x)y=0$, put $y_1(x)=\sqrt{x}\,e^x$. A second independent solution near zero on the positive side has the form

$$y_2(x)=y_1(x)\log x+\sqrt{x}\sum_{k=0}^{\infty} b_k x^k.$$

After a real number $b_0$ is fixed, substitution into the equation determines the coefficients; the first three relations are

$$b_1=b_0-1,\qquad b_2=\frac{2b_1-1}{4},\qquad b_3=\frac{6b_2-1}{18}.$$

The general real solution on an interval $0<x<\varepsilon$ where both solutions are defined is $A y_1+B y_2$ for real constants $A,B$.

## Depends on

- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Frobenius solutions on the positive side of a singular point](positive-side-frobenius-solution.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [A repeated half-root with an exponential series factor](repeated-half-root-exponential-solution.md): the logarithmic term multiplies the normalized first solution, not the new power series.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): restricted to $x>0$ this gives the derivative $1/x$ of the real logarithm in the logarithmic term.

## Expansion

Supply the substitution for the logarithmic companion, whose calculation is posed as an exercise in the closing paragraph of Example 7.3.2, p. 344, and justify independence of the two displayed solutions. Attach the second-order one-variable product rule on the positive interval, where both factors are twice differentiable.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §7.3.1, Example 7.3.2, p. 344: the logarithmic ansatz, the first three coefficient relations and the general solution are stated. The coefficient calculation is posed as an exercise in the text of the example, not a separately numbered exercise. See also §7.3.2(iv), p. 346, for the repeated-root pattern.
