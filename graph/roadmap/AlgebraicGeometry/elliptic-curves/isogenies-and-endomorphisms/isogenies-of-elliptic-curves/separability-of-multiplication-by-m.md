# Multiplication by m is separable exactly when the characteristic does not divide m

Multiplication by a nonzero integer $m$ on an elliptic curve is a separable isogeny exactly when the characteristic of the base field does not divide $m$.

Let $E$ be an elliptic curve over a field $k$ and $m$ a nonzero integer, so that $[m]\colon E\to E$, $P\mapsto mP$, is a nonzero [isogeny](isogeny-of-elliptic-curves.md). Then $[m]$ is separable if and only if $\operatorname{char}k$ does not divide $m$. In particular $[m]$ is separable in characteristic $0$, and in characteristic $p\gt 0$ it is inseparable exactly when $p\mid m$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)

## Proof depends on

- [Multiplication by m has degree m squared](degree-of-multiplication-by-m.md), for $[m]\ne0$ and $\deg[m]=m^2$
- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md), for the inseparable case
- [Torsion Cardinality](../../../not-yet-classified/smul-some-eq-zero-iff.md), for the kernel of $[m]$ as the origin together with the affine points at which $\psi_m$ vanishes

## Expansion

Sutherland's proof works on curves $y^2=x^3+Ax+B$, in characteristic other than $2$ and $3$, with the division polynomials $\phi_n$ and $\psi_n^2$ viewed as polynomials in $x$. If the characteristic does not divide $n$, the derivative of $\phi_n$ has leading term $n^2x^{n^2-1}\ne0$; since $\phi_n$ and $\psi_n^2$ are coprime, the derivative of $\phi_n/\psi_n^2$ is then nonzero (his Lemma 5.1), and $[n]$ is separable by the derivative criterion. If the characteristic divides $n$, the coefficient $n^2$ of $x^{n^2-1}$ in $\psi_n^2$ vanishes, so $\psi_n^2$ has degree less than $n^2-1$; the kernel of $[n]$ then has fewer than $n^2=\deg[n]$ points, and $[n]$ is inseparable because the kernel of a nonzero isogeny has its separable degree as order.

Galbraith's proof works in every characteristic: the invariant differential $\omega_E$ satisfies $[m]^*\omega_E=m\,\omega_E$ (his Theorem 9.7.2 and Corollary 9.7.3), and a morphism of curves is separable exactly when its pullback of differentials is nonzero (his Lemma 8.5.35).

A third route goes through abelian schemes: $E$ is an abelian variety of dimension $1$ ([The principal polarization of an elliptic curve](../../principal-polarization-of-an-elliptic-curve.md), item 1), and for $n=|m|$ the page on [isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md) (item 2, over $S=\operatorname{Spec}k$ with $g=1$) makes $[n]$ finite and flat, étale exactly when the characteristic does not divide $n$; it remains to compare étaleness with separability for such an isogeny of curves, of which Galbraith gives one direction: a separable isogeny is unramified (Section 9.6, after Lemma 9.6.4).

A good expansion adds pages for the derivative criterion for separability through the $x$-coordinate map, which Sutherland's Lecture 4 states without proof for curves $y^2=f(x)$ (Definition 4.31 and Remark 4.32), for the leading coefficients of the univariate division polynomials on a general Weierstrass model, and, for characteristic $2$, for the action of isogenies on the invariant differential or for the comparison of étaleness with separability.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Theorem 5.25 and the second part of its proof, with Lemma 5.1 and Theorem 5.8.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 4: Isogenies](https://math.mit.edu/classes/18.783/2021/LectureNotes4.pdf), Definition 4.31 and Remark 4.32.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.7.2 and Corollary 9.7.3 with its proof sketch, and Section 9.6 after Lemma 9.6.4.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 8, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch8.pdf) (numbering of the extended version), Lemma 8.5.35.
