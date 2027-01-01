# Canonical Green kernel from endpoint solutions

Let $I=(a,b)\subseteq\mathbb R$ and $H=L^2(I,r\,dx;\mathbb C)$, with $1/p,q,r$ real and locally integrable and $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=(-(u^{[1]})'+qu)/r$. The maximal domain consists of $u\in H$ for which $u,u^{[1]}$ have locally absolutely continuous representatives and $\tau u\in H$. An endpoint is limit circle if all solutions of $\tau u=zu$ are square integrable near it for one spectral parameter; by Weyl’s alternative this then holds for every $z\in\mathbb C$. Otherwise it is limit point.

At each limit-circle endpoint $e$, fix a real $v_e$ in the maximal domain such that $W_e(v_e,h)\ne0$ for some $h$ in that domain. Here $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$ and $W_e$ is its one-sided limit from $I$. Let $A$ act as $\tau$ on the maximal-domain vectors satisfying $W_e(v_e,u)=0$ at each such endpoint, with no condition at a limit-point endpoint. This realization is self-adjoint, so every nonreal $z$ belongs to its resolvent set. For $z\in\rho(A)$, meaning $A-zI:D(A)\to H$ has a bounded everywhere-defined inverse, write $R_A(z)=(A-zI)^{-1}$.

There are nonzero solutions $u_a,u_b$ of $\tau u=zu$ square integrable near $a,b$, respectively, and satisfying the corresponding separated condition when imposed. With the bilinear Wronskian just defined, for $g\in H$ the action of $R_A(z)$ is integration against $G(z,x,y)g(y)r(y)\,dy$ in $y$, where

$$G(z,x,y)=\frac{u_a(z,\min(x,y))u_b(z,\max(x,y))}{W(u_b(z),u_a(z))}.$$

The denominator is the nonzero constant Wronskian at that parameter. The diagonal in the following tests uses this kernel, not an arbitrary representative of an integral operator.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for two solutions the ordinary alternating determinant is weighted by $p$ as in (9.5), interpreted through the quasi-derivatives.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Variation of parameters in quasiderivative coordinates](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/variation-of-parameters-in-quasiderivative-coordinates.md)
- [Self-adjointness under separated Sturm–Liouville conditions](self-adjointness-under-separated-sturm-liouville-conditions.md)

## Expansion


[Variation of parameters in quasiderivative coordinates](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/variation-of-parameters-in-quasiderivative-coordinates.md) supplies the inhomogeneous solution formula, and [Self-adjointness under separated Sturm–Liouville conditions](self-adjointness-under-separated-sturm-liouville-conditions.md) supplies the boundary-form criterion for the realization. Still needed are Weyl’s identification of the boundary-form classification with square integrability of solutions (Theorem 9.9, pp. 227–228), the construction of both nonzero endpoint solutions using compactly supported forcing, and the argument that their Wronskian is nonzero and the resulting kernel represents the resolvent for all $g\in H$ (Lemma 9.7, pp. 224–225).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.4, (2.69)–(2.71), p. 83; §9.1, (9.1)–(9.7), pp. 217–218, and Lemma 9.2, (9.10), p. 219; §9.2, Theorem 9.6 and the preceding paragraph, p. 223, Lemma 9.7 and (9.27)–(9.29), pp. 224–225, and Theorem 9.9, pp. 227–228.
