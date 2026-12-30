# Second-order norm asymptotics for the Volterra inverse on left half-plane rays

On complex $L^2(0,1)$ let $(Vf)(x)=\int_0^x f(y)\,dy$ and $R(z)=(I-zV)^{-1}$. Take real $c<0$ and $d$ with $c^2+d^2=1$ and write $z=r(c+id)$, $r>0$. On the negative real axis $\|R(-r)\|=1$ for every $r$. For each fixed oblique ray ($d\ne0$),

$$
 1<\|R(r(c+id))\|<\frac1{|c|},\qquad
 \lim_{r\to\infty}r^2\!\left(\frac1{|c|}-\|R(r(c+id))\|\right)=\frac{\pi^2d^4}{2|c|^3}.
$$

In particular the limiting norm depends on the direction, and the finite-radius norm approaches it strictly from below. These are fixed-ray limits, not estimates uniform up to the imaginary axis.

## Depends on

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The derivative with one endpoint fixed has empty spectrum](empty-spectrum-of-the-left-endpoint-derivative.md): bounded resolvent of the left-endpoint derivative.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recovery of an absolutely continuous function from its derivative.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): density of smooth approximants.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Cauchy–Schwarz on each initial interval.
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): derivatives of real-variable composites such as $e^{i\kappa x}$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of the exponential, for the phase factors.
- [Modulus of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): the unit modulus of $e^{i\kappa x}$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): endpoint term for the squared modulus.
- [Wirtinger's inequality for periodic functions](../../../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/isoperimetric-inequality/wirtinger-inequality-for-periodic-functions.md): Wirtinger's inequality for continuous, piecewise $C^1$ periodic functions.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): first-order expansion of $(c^2+\varepsilon)^{-1/2}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.4, Problem 2.20, printed p. 88, for the setting used here: the derivative on $L^2(0,1)$ with zero value at the left endpoint, the inverse of the integration operator $V$. Computing its resolvent is posed there as an exercise. The main result is derived here.

## Expansion

- Check the left-endpoint derivative and its inverse against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §2.4, Problem 2.20, printed p. 88.
