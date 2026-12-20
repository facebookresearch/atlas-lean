# Square norm of an associated Legendre angular mode

Let $\ell,m$ be integers with $0\le m\le\ell$. Use the Legendre polynomial with $P_\ell(1)=1$,

$$P_\ell(x)=\frac{1}{2^\ell\ell!}\frac{d^\ell}{dx^\ell}(x^2-1)^\ell,$$

and write $P_\ell^m(x)=(-1)^m(1-x^2)^{m/2}P_\ell^{(m)}(x)$ for the associated Legendre function of nonnegative order. Its square norm in Lebesgue measure, without a probability normalization, is

$$\int_{-1}^{1}|P_\ell^m(x)|^2\,dx=\frac{2}{2\ell+1}\frac{(\ell+m)!}{(\ell-m)!}.$$

Thus the separated angular factor $P_\ell^m(\cos\theta)$ has unit norm in $L^2((0,\pi),\sin\theta\,d\theta)$ after multiplication by $\sqrt{(2\ell+1)(\ell-m)!/[2(\ell+m)!]}$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the square norm is the integral of the squared modulus in the specified measure.
- [Associated Legendre functions on the interval](../../operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md): the convention for $P_\ell$ and $P_\ell^m$ used here.

## Proof depends on

- [Hilbert basis of orthogonal polynomials on $[-1, 1]$](../../hilbert-spaces/orthogonal-polynomial-hilbert-basis.md): the Legendre polynomial $P_\ell$ is orthogonal to every polynomial of lower degree for weight one. In fact, Rodrigues’ formula also gives this directly by integrating by parts $\ell$ times; the last derivative of a lower-degree polynomial vanishes. For the ordinary square norm, the same calculation against $P_\ell$ gives $2^{-\ell}a_\ell\int_{-1}^1(1-x^2)^\ell dx$, where its leading coefficient is $a_\ell=(2\ell)!/[2^\ell(\ell!)^2]$. The last integral starts at $2$ for $\ell=0$ and is $2\ell/(2\ell+1)$ times its predecessor, by integrating the derivative of $x(1-x^2)^\ell$ for $\ell\ge1$. This yields $2/(2\ell+1)$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): put $Q=(1-x^2)^mP_\ell^{(m)}$. The integral of $|P_\ell^m|^2$ is $\int_{-1}^1 P_\ell^{(m)}Q$. Integrating by parts $m$ times moves the derivatives onto $Q$ with sign $(-1)^m$; its derivatives of orders below $m$ vanish at both endpoints. The polynomial $(-1)^mQ^{(m)}$ has degree $\ell$ and leading coefficient $a_\ell(\ell+m)!/(\ell-m)!$. Subtracting that factorial ratio times $P_\ell$ therefore leaves a polynomial orthogonal to $P_\ell$. The integral is precisely the ratio times the ordinary square norm.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): with $\varphi=\cos$, injective and differentiable on $(0,\pi)$ with $|\varphi'|=\sin$, the substitution $x=\cos\theta$ turns the integral over $[-1,1]$ into the integral over $(0,\pi)$ with weight $\sin\theta\,d\theta$, which gives the normalization of $P_\ell^m(\cos\theta)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=277), AMS Graduate Studies in Mathematics 157 (2014), §10.3, Problem 10.7, printed p. 265, with the order-zero norm in Problem 10.6 on the same page. Evaluating the squared norm is posed as an exercise in Problem 10.7. The polar change of variable and definitions are (10.28), (10.31)–(10.32), p. 262, and the normalized nonnegative-order eigenfunction is Theorem 10.7, (10.37), p. 263.
