# Green kernel traces for the interior Weyl matrix

Let $G(z,x,y)$ be the canonical separated resolvent kernel relative to $r(y)\,dy$, at nonreal $z$. From the two sides of the diagonal it is $u_a(z,\min(x,y))u_b(z,\max(x,y))/W(u_b,u_a)$, where $W(f,g)=fg^{[1]}-f^{[1]}g$. Set $D_x=p(x)\partial_x$, $D_y=p(y)\partial_y$. The entries of $M(z)$ are given by the following interior traces:

$$M_{11}=G(z,x_0,x_0),\qquad M_{12}=M_{21}=\left.\tfrac12(D_x+D_y)G\right|_{x=y=x_0},\qquad M_{22}=\left.D_xD_yG\right|_{x=y=x_0}.$$

The derivatives in this formula are evaluated on the off-diagonal expressions and then traced to $x=y=x_0$. The averaged first derivative has a common trace even though the two traces of $D_xG$ need not agree.

## Depends on

- [Opposite-end Weyl coefficients at an interior point](opposite-end-weyl-coefficients-at-an-interior-point.md)
- [Matrix from the left and right Weyl coefficients](matrix-from-the-left-and-right-weyl-coefficients.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

Attach the endpoint product formula (9.28) for the canonical resolvent kernel used to evaluate its two traces in (9.105), pp. 224, 246.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=258), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.6, (9.104)–(9.105) and the following note on the off-diagonal entries, p. 246; §9.2, (9.27)–(9.28), p. 224.
