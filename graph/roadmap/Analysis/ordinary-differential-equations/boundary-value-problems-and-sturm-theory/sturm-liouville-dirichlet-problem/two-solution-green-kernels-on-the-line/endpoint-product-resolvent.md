# Endpoint-product representation of the Schrödinger resolvent

Let $-\infty\le a<b\le+\infty$ and let $q$ be real and locally integrable on $(a,b)$. Let $A$ be a separated self-adjoint realization of $-f''+qf$ in $L^2((a,b),dt)$ with Lebesgue measure. Its domain is selected from the functions $f\in L^2$ with $f,f'$ locally absolutely continuous and $-f''+qf\in L^2$ by imposing independently at each endpoint either no condition or $\lim_{t\to e}W(v_e,f)(t)=0$ for a fixed real function $v_e$ in this maximal domain, with $t$ approaching $e$ from inside the interval. Here $W(v,f)=vf'-v'f$. Fix $z$ for which $A-zI$ has a bounded inverse, with $I$ the identity. There are nonzero solutions $u_a,u_b$ of $-u''+qu=zu$ that are square integrable near their respective endpoints and satisfy the condition there if one is imposed. Each solution and its first derivative are locally absolutely continuous. Each solution satisfies the equation almost everywhere. Their Wronskian $W(u_b,u_a)$ is constant and nonzero. The continuous integral kernel of $(A-zI)^{-1}$ is

$$G(z,x,y)=\frac{u_a(\min\{x,y\})u_b(\max\{x,y\})}{W(u_b,u_a)},\qquad x,y\in(a,b).$$

In particular, for compactly supported $g\in L^2((a,b),dt)$, the continuous representative of $(A-zI)^{-1}g$ at $x$ is $\int_a^b G(z,x,y)g(y)\,dy$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Proof depends on

- [Variation of constants for the Schrödinger equation](schrodinger-variation-of-constants.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.2, Lemma 9.7, (9.27)–(9.28), pp. 224–225. https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
