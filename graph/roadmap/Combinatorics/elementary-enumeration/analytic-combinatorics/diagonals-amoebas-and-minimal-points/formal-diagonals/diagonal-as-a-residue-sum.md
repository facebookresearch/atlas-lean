# Residue sum for a rational bivariate diagonal

Let $H$ be the Taylor series at the origin of $A(x,y)/B(x,y)$, where $A,B\in\mathbb C[x,y]$ are coprime and $B(0,0)\ne0$. Take $r,s>0$ so that $B$ does not vanish and the Taylor series converges absolutely to $A/B$ on $|x|<r$, $|y|<s$. Fix $0<\rho<r$, and let $C_\rho$ be the counterclockwise circle $|w|=\rho$. For every $|t|<\rho s$, the main diagonal $h(t)=\sum_{n\ge0}[x^ny^n]H\,t^n$ satisfies

$$
h(t)=\sum_{\substack{|\alpha|<\rho\\\alpha\text{ a pole of }J_t}}\operatorname{Res}_{w=\alpha}J_t(w),
\qquad J_t(w)=\frac{A(w,t/w)}{wB(w,t/w)}.
$$

The sum includes $w=0$ if it is a pole of $J_t$, and poles need not be simple.

## Depends on

- [Directional diagonal of a formal power series](directional-diagonal.md)
- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md)
- [Residue theorem for a curve winding once around its inside](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [Theorem 2.32, proof, pp. 63–64, and Eq. (2.11), p. 64](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=64).
