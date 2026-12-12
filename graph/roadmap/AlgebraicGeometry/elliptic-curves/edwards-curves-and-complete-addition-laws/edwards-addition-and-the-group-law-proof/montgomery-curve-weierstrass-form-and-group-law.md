# The Weierstrass form of a Montgomery curve and its group law

The substitution $(x,y)\mapsto(Bx,B^2y)$ takes the Montgomery curve $By^2=x^3+Ax^2+x$ to the Weierstrass elliptic curve $V^2=U^3+ABU^2+B^2U$, and the chord-and-tangent law it carries back reads $x_3=B\lambda^2-A-x_1-x_2$, $y_3=\lambda(x_1-x_3)-y_1$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$, let $A,B\in k$ with $B\ne0$ and $A^2\ne4$, let $M_{A,B}:By^2=x^3+Ax^2+x$ be the [Montgomery curve](../montgomery-curve.md), and let $W$ be the Weierstrass curve $V^2=U^3+ABU^2+B^2U$. Then:

1. $W$ is an elliptic curve: its discriminant is nonzero.
2. The map $\phi(x,y)=(Bx,B^2y)$ is a bijection from the solutions $(x,y)\in k^2$ of $M_{A,B}$ onto the solutions $(U,V)\in k^2$ of $W$. With $\phi(\infty)=O$, the point at infinity of $W$, it is a bijection $M_{A,B}(k)\to W(k)$, and $M_{A,B}(k)$ is an abelian group with neutral element $\infty$ under the law that makes $\phi$ a group isomorphism.
3. In this group $-(x,y)=(x,-y)$, and for points $(x_1,y_1),(x_2,y_2)$ of $M_{A,B}$ over $k$:
   - if $x_1\ne x_2$, then $(x_1,y_1)+(x_2,y_2)=(x_3,y_3)$ with $\lambda=(y_2-y_1)/(x_2-x_1)$;
   - if $y_1\ne0$, then $(x_1,y_1)+(x_1,y_1)=(x_3,y_3)$ with $x_2=x_1$ and $\lambda=(3x_1^2+2Ax_1+1)/(2By_1)$;

   where in both cases

    $$
    x_3=B\lambda^2-A-x_1-x_2,\qquad y_3=\lambda(x_1-x_3)-y_1 .
    $$

## Depends on

- [Montgomery curve](../montgomery-curve.md)

## Proof depends on

None.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Chapter 9: the proof of Lemma 9.12.4 (the substitution $(x,y)\mapsto(Bx,B^2y)$ to a Weierstrass equation, its extension to the points at infinity and its compatibility with the group laws, p. 193) and the proof of Lemma 9.12.5 (the $x$-coordinate of a chord sum on the Montgomery curve, p. 193).
- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, proof of Theorem 3.2, p. 8 (the chord and tangent formulas, both coordinates, on $(1/e)v^2=u^3+(4/e-2)u^2+u$, that is for $B=1/e$ and $A=4/e-2$).
