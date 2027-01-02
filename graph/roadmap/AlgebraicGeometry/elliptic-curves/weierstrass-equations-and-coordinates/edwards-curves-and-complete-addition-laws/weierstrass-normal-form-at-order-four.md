# Weierstrass normal form at a point of order four

**Lemma.** Let $k$ be a field of characteristic different from $2$, let $E$ be an elliptic curve over $k$ in Weierstrass form with identity at infinity, and let $P\in E(k)$ have exact order $4$. Complete the square in the Weierstrass equation and translate the horizontal coordinate so that the double $[2]P$ is at $(0,0)$. If $P=(u_4,v_4)$ in the resulting affine coordinates $(u,v)$, then $u_4v_4\ne0$ and the equation is

$$
v^2=u^3+\left(\frac{v_4^2}{u_4^2}-2u_4\right)u^2+u_4^2u.
$$

## Proof depends on

- [Variable changes give additive equivalences of points](../weierstrass-curves/variable-changes-on-affine-weierstrass-points/variable-change-add-equiv.md)

## Proof

Completing the square and translating the horizontal coordinate are Weierstrass variable changes preserving the point at infinity and the group law. After completing the square, negation changes the sign of the vertical coordinate. Thus the nonidentity point $[2]P$ has vertical coordinate zero, and translating its horizontal coordinate to zero gives an equation $v^2=u^3+A_2u^2+A_4u$ for some $A_2,A_4\in k$. If $v_4=0$, then $P=-P$, contrary to its order. If $u_4=0$, the equation would give $v_4=0$.

The tangent at $P$ meets the cubic also at $-[2]P=[2]P=(0,0)$. Equating its slope from the cubic equation with the slope $v_4/u_4$ gives

$$
2v_4^2=u_4(3u_4^2+2A_2u_4+A_4).
$$

Twice the equation of the curve at $P$ gives $2v_4^2=2u_4^3+2A_2u_4^2+2A_4u_4$. Comparing the two expressions yields $u_4^3=A_4u_4$. Hence $A_4=u_4^2$, and the equation at $P$ gives $A_2=v_4^2/u_4^2-2u_4$.

## Sources

- D. J. Bernstein and T. Lange, “Faster Addition and Doubling on Elliptic Curves,” *ASIACRYPT 2007*, LNCS 4833, pp. 29–50 (2007), <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>. Author version: proof of Theorem 2.1, p. 4, through the determination of the two coefficients.
