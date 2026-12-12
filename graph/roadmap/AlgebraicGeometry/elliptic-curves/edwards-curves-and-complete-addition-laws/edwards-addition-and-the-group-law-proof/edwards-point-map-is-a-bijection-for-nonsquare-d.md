# The point map is a bijection for non-square $d$

The point map from the Edwards curve $x^2+y^2=c^2(1+dx^2y^2)$ to the Montgomery curve $(1/e)v^2=u^3+(4/e-2)u^2+u$ is injective, and it is a bijection onto all $k$-points of the Montgomery curve when $d$ is not a square in $k$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$ and let $c,d\in k$ with $c\ne0$, $d\ne0$ and $dc^4\ne1$; put $e=1-dc^4$. Let the Edwards curve $C$, the Montgomery curve $E$ and the point map $\psi:C(k)\to E(k)$ be as in [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md); here $C(k)$ is the set of solutions $(x,y)\in k^2$ of $x^2+y^2=c^2(1+dx^2y^2)$, and $E(k)$ consists of the solutions $(u,v)\in k^2$ of $(1/e)v^2=u^3+(4/e-2)u^2+u$ together with the point at infinity $\infty$; $\psi$ sends $(0,c)$ to $\infty$ and $(0,-c)$ to $(0,0)$.

1. $\psi$ is injective.
2. If $d$ is not a square in $k$, then $\psi$ is a bijection $C(k)\to E(k)$. Every $(u,v)\in E(k)$ other than $\infty$ and $(0,0)$ then has $v\ne0$ and $u\ne-1$, and its preimage is

    $$
    \psi^{-1}(u,v)=\Bigl(\frac{2cu}{v},\ \frac{c(u-1)}{u+1}\Bigr).
    $$

In the notation of [Twisted Edwards curve](../twisted-edwards-curve.md), $C$ is the image of $E_{1,dc^4}$ under $(x,y)\mapsto(cx,cy)$; there $a=1$ is a square, and $dc^4$ is a non-square exactly when $d$ is, as in [the completeness of the twisted Edwards addition law](../twisted-edwards-addition-law-is-complete.md).

## Depends on

- [Twisted Edwards curve](../twisted-edwards-curve.md)
- [Montgomery curve](../montgomery-curve.md)
- [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>: the paragraph before Theorem 3.3 (for non-square $d$, the Edwards points with the Edwards addition law form a group isomorphic to $E(k)$, p. 6), the inverse rational map $(x,y)\mapsto(u,v)$ in the proof of Theorem 2.1 and the scaling $(x,y)\mapsto(cx,cy)$ in the notes on isomorphisms after it (p. 5).
