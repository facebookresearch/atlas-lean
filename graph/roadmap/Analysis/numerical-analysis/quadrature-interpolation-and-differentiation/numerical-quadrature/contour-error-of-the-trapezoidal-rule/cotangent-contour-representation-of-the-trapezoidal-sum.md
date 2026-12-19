# Cotangent contour representation of the trapezoidal sum

**Lemma (Javed–Trefethen, Section 4, (4.1)).** Let $a>0$, let $F$ be holomorphic on $\{z\in\mathbb C:|\operatorname{Im}z|<a\}$, and suppose its restriction $f$ to the real axis is real-valued. For $0<b<a$, let $\Gamma_b$ be the positively oriented boundary of the rectangle with vertices $-ib$, $1-ib$, $1+ib$, and $ib$. For every integer $n\ge 1$, the composite trapezoidal rule $T_n(f;0,1)$ on $n$ equal subintervals satisfies

$$
T_n(f;0,1)=\int_{\Gamma_b}F(z)\frac{\cot(\pi n z)}{2i}\,dz.
$$

Take the principal value on each vertical edge separately, deleting a symmetric gap about $0$ on the left and about $1$ on the right. The cotangent factor has residue $1/(2\pi i n)$ at each node $k/n$ for $0\le k\le n$. The residue calculation gives full weight to the interior nodes and half weight to the two boundary nodes under this principal-value convention.

## Depends on

- [Composite trapezoidal rule](../trapezoidal-integral.md)
- [Holomorphic function](../../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Residue theorem for a simple closed curve](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, (4.1), p. 4. <https://doi.org/10.1098/rspa.2013.0571> [Oxford manuscript](https://ora.ox.ac.uk/objects/uuid:c3ba1276-d306-4497-beb5-b197132c71bb/files/mb1f9ca604ac6e898ca4226f43381f7d7): Figure 1 and Section 4, (14) and its principal-value qualification, pp. 5–6.
