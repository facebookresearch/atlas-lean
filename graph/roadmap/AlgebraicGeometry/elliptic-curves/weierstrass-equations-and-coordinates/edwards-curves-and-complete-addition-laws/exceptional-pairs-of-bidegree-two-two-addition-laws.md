# Exceptional pairs of addition laws of bidegree (2,2)

Nonzero addition laws of bidegree $(2,2)$ on a Weierstrass curve correspond, up to scaling, to points $(a:b:c)$ of the projective plane, and a pair $(P_1,P_2)$ is exceptional for the law of $(a:b:c)$ exactly when $P_1-P_2$ lies on the line $ax+by+cz=0$.

**Theorem.** Let $E$ be an elliptic curve over a field $k$ given by a Weierstrass equation. There is a bijection between $\mathbb{P}^2(k)$ and the set of equivalence classes of nonzero addition laws of bidegree $(2,2)$ on $E$ with the following property: if $(a:b:c)\in\mathbb{P}^2(k)$ and $P_1,P_2\in E(K)$ for an extension field $K$ of $k$, then $(P_1,P_2)$ is exceptional for the law corresponding to $(a:b:c)$ if and only if $P_1-P_2$ lies on the intersection of $E(K)$ with the line $ax+by+cz=0$ in $\mathbb{P}^2(K)$.

Consequently, two laws whose lines are distinct and meet in a point of $\mathbb{P}^2(k)$ not on $E$ form a complete system, for instance the laws of the lines $y=0$ and $z=0$, which meet at $(1:0:0)$, or of $by+cz=0$ and $b'y+c'z=0$ with $bc'-b'c\ne0$.

## Depends on

- [Addition laws and complete systems on a Weierstrass curve](addition-laws-on-a-weierstrass-curve.md)

## Proof depends on

- [The complement of the point at infinity](../elliptic-curves-in-projective-coordinates/range-zero-section-eq-compl-basic-open.md): the affine chart $Z\ne 0$ of $E$ away from $O=(0:1:0)$.
- [Functions with a pole of order at most three at infinity](../weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/valuation-at-infinity-le-exp-three-iff.md): the span of $1,x,y$ in the affine coordinate ring, with $x=X/Z$ and $y=Y/Z$.
- [The decomposition as $p(x)+q(x)y$](../weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/exists-unique-eq-add-mul-affine-y.md): uniqueness of $p,q\in k[x]$.

## Expansion

For a divisor $D$ on $T=E$ or $E\times E$, write $L(D)=\{0\}\cup\{f\in k(T)^\times:\operatorname{div}(f)+D\ge 0\}$.

- The identification of $L(3O)$ with the functions in the affine coordinate ring having pole order at most three at $O$.
- The pullbacks $V,H,\nabla,\Delta$ of $O$ on $E\times E$ under the two projections, addition and subtraction $s(P_1,P_2)=P_1-P_2$, respectively, with $\Delta$ the diagonal.
- The divisor formula $\operatorname{div}(h_0)=\Delta+\nabla-2V-2H$ for $h_0=X_1/Z_1-X_2/Z_2$.
- The bidegree $(2,2)$ law with third coordinate $Z_0=h_0^3Z_1^2Z_2^2$.
- The linear isomorphism $(X_3,Y_3,Z_3)\mapsto Z_3/Z_0$ from the space of bidegree $(2,2)$ laws before quotienting by scalars to $L(3\Delta)$ (Section 2 lemma and Section 4).
- The pullback isomorphism $s^*:L(3O)\to L(3\Delta)$ for the subtraction map with connected fibres.
- For a nonzero triple $(a,b,c)\in k^3$, the exceptional divisor $s^*(\operatorname{div}(ax+by+c)+3O)$ of the law with $Z_3=s^*(ax+by+c)Z_0$, with support exactly $s^{-1}(E\cap\{aX+bY+cZ=0\})$.

## Sources

- W. Bosma and H. W. Lenstra, Jr., "Complete systems of two addition laws for elliptic curves", *Journal of Number Theory* 53(2):229–240, 1995, doi:10.1006/jnth.1995.1088, author-hosted scan of the printed article, <https://www.math.ru.nl/~bosma/pubs/JNT1995.pdf>, Theorem 2 (p. 230), the paragraph following it (p. 231), and Section 4 (pp. 234–235).
