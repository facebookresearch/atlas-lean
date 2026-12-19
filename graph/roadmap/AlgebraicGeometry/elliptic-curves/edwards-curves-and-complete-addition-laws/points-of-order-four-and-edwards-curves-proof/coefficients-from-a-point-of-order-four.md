# Coefficients of the normal form from a point of order four

On $v^2=u^3+a_2u^2+a_4u$, a point $(u_4,v_4)$ whose double is $(0,0)$ determines the coefficients: $a_4=u_4^2$ and $a_2=v_4^2/u_4^2-2u_4$; moreover $d=1-4u_4^3/v_4^2$ is neither $0$ nor $1$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$ and let $E$ be the elliptic curve $v^2=u^3+a_2u^2+a_4u$ over $k$ (its discriminant is nonzero). Let $(u_4,v_4)\in E(k)$ be an affine point with $[2](u_4,v_4)=(0,0)$. Then:

1. $v_4\ne0$ and $u_4\ne0$;
2. $a_4=u_4^2$ and $a_2=v_4^2/u_4^2-2u_4$;
3. $d=1-4u_4^3/v_4^2$ satisfies $d\ne0$ and $d\ne1$, and $a_2=2u_4(1+d)/(1-d)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, proof of Theorem 2.1, p. 4 (the tangent at the point passes through $(0,0)$, which gives $r_1^2=a_4$ and the formula for $a_2$; $d\ne1$ since $r_1\ne0$, and $d\ne0$ since otherwise the cubic is $r(r+r_1)^2$).
- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, proof of Theorem 3.3, p. 5 (the same normal form and $d\notin\{0,1\}$).
