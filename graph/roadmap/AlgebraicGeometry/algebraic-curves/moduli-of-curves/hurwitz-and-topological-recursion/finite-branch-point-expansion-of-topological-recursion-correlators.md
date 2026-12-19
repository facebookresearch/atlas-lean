# Finite branch-point expansion of topological recursion correlators

**Proposition (Eynard, Proposition 4.1, p. 557; expansion and support bound).** Let $(\Sigma,x,y,B)$ be a regular spectral curve with a finite set $\mathcal R$ of simple branch points. At each $a\in\mathcal R$, choose $s_a^2=x-x(a)$. For $d\ge 0$, use the residue forms of equation (4.19), with $(-1)!!=1$:

$$d\xi_{a,d}(z)=-\frac{(2d-1)!!}{2^d}\operatorname{Res}_{w=a}\bigl(B(z,w)s_a(w)^{-2d-1}\bigr).$$

The residue is taken in the second variable of the bidifferential, leaving a one-form in $z$. For integers $g\ge 0$ and $n\ge 1$ with $2g-2+n>0$, the Eynard–Orantin correlator $\omega_{g,n}$ has an expansion

$$\omega_{g,n}(z_1,\ldots,z_n)=\sum_{(a_1,\ldots,a_n)\in\mathcal R^n}\ \sum_{\substack{d_1,\ldots,d_n\ge 0\\d_1+\cdots+d_n\le 3g-3+n}} A_{g,n}(a_1,d_1;\ldots;a_n,d_n)\prod_{i=1}^n d\xi_{a_i,d_i}(z_i),$$

where the $A_{g,n}$ are scalar coefficients depending on the spectral curve. The index bound is on the sum of the external indices, not on each index separately.

The local calculation in (4.18) expands the difference between $B$ and its pullback under the local involution in the first variable. Substitution into the residue recursion gives the products of residue forms in (4.20); Proposition 4.1 gives the support bound in (4.21).

## Depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)

## Sources

- B. Eynard, *Invariants of spectral curves and intersection theory of moduli spaces of complex curves*, Commun. Number Theory Phys. 8 (2014), §4.1, equation (4.2), p. 553; §4.2, equations (4.18)–(4.21) and Proposition 4.1, pp. 556–557, [doi:10.4310/CNTP.2014.v8.n3.a4](https://doi.org/10.4310/CNTP.2014.v8.n3.a4).
