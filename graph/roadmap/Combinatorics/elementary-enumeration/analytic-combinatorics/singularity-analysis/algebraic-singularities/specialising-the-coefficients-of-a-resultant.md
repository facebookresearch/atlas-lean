# Specialising the coefficients of a resultant

Let $\ell,m\ge0$ be integers with $\ell+m\ge1$, and let

$$P(z,x)=\sum_{j=0}^{\ell}a_j(z)x^{\ell-j},\qquad Q(z,x)=\sum_{k=0}^{m}b_k(z)x^{m-k}$$

have coefficients $a_j,b_k\in\mathbb C[z]$. Let $R(z)=R_{\ell,m}(P,Q)$ be their [resultant with respect to $x$, with prescribed degrees $\ell$ and $m$](sylvester-resultant-with-prescribed-degrees.md), formed over the field $\mathbb C(z)$. Then $R(z)\in\mathbb C[z]$, and for every $z_0\in\mathbb C$

$$R(z_0)=R_{\ell,m}\bigl(P(z_0,\cdot),Q(z_0,\cdot)\bigr),$$

the resultant over $\mathbb C$ with the same prescribed degrees $\ell$ and $m$, also when $a_0(z_0)=0$ or $b_0(z_0)=0$.

## Depends on

- [Sylvester resultant with prescribed degrees](sylvester-resultant-with-prescribed-degrees.md)

## Remarks

The source's claims beyond the statement above. Flajolet and Sedgewick, Appendix B.1, printed p. 740: "For instance, take $P(x) = tx - 2$ and $Q(x) = tx^2 - 4$ (with $t$ a parameter); the resultant with respect to $x$ is $R = 4t(1 - t)$. Indeed, the condition $R = 0$ corresponds to either a common root ($t = 1$ for which $P(2) = Q(2) = 0$) or to some degeneracy in degree ($t = 0$ for which $P(x) = -2$ and $Q(x) = -4$ have no common zero)."

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants": the field of coefficients "may be specialized as $\mathbb Q$, $\mathbb C$, $\mathbb C(z)$", and "By its definition, the resultant is a polynomial form in the coefficients of $P$ and $Q$", printed p. 739; coefficients depending on parameters, printed p. 740. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
