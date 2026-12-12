# Specialising the coefficients of a resultant

Let $R$ and $S$ be commutative rings, let $\varphi:R\to S$ be a ring homomorphism, let $f,g\in R[X]$ and let $m,n\ge0$ be integers. Write $\varphi f$ and $\varphi g$ for the polynomials of $S[X]$ obtained by applying $\varphi$ to the coefficients. Then the [resultants with prescribed degrees $m$ and $n$](sylvester-resultant-with-prescribed-degrees.md) satisfy

$$\operatorname{Res}_{m,n}(\varphi f,\varphi g)=\varphi\bigl(\operatorname{Res}_{m,n}(f,g)\bigr).$$

The prescribed degrees are the same on both sides, also when $\varphi$ sends the leading coefficient of $f$ or of $g$ to $0$.

For instance, let $P=\sum_{j=0}^{\ell}a_j(z)x^{\ell-j}$ and $Q=\sum_{k=0}^{m}b_k(z)x^{m-k}$ have coefficients in $\mathbb C[z]$. Taking for $\varphi$ the inclusion $\mathbb C[z]\to\mathbb C(z)$, their resultant with prescribed degrees $\ell$ and $m$ formed over the field $\mathbb C(z)$ is the polynomial $R(z)=\operatorname{Res}_{\ell,m}(P,Q)\in\mathbb C[z]$; taking for $\varphi$ evaluation at $z_0\in\mathbb C$, its value is $R(z_0)=\operatorname{Res}_{\ell,m}\bigl(P(z_0,\cdot),Q(z_0,\cdot)\bigr)$, also when $a_0(z_0)=0$ or $b_0(z_0)=0$.

## Remarks

The source's claims beyond the statement above. Flajolet and Sedgewick, Appendix B.1, printed p. 740: "For instance, take $P(x) = tx - 2$ and $Q(x) = tx^2 - 4$ (with $t$ a parameter); the resultant with respect to $x$ is $R = 4t(1 - t)$. Indeed, the condition $R = 0$ corresponds to either a common root ($t = 1$ for which $P(2) = Q(2) = 0$) or to some degeneracy in degree ($t = 0$ for which $P(x) = -2$ and $Q(x) = -4$ have no common zero)."

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.resultant_map_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L137 "Polynomial.resultant_map_map").
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants": the field of coefficients "may be specialized as $\mathbb Q$, $\mathbb C$, $\mathbb C(z)$", and "By its definition, the resultant is a polynomial form in the coefficients of $P$ and $Q$", printed p. 739; coefficients depending on parameters, printed p. 740. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
