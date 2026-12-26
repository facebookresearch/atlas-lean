# One-coordinate coefficient localisation at a multiple point

Let $F(z)=\sum_r a_r z^r$ be a convergent power series in $d\ge2$ variables, with a point $p=(p',p_d)$ that is a strictly minimal contributing point of $F$ in an $\ell^1$-unit direction $\rho$ with $\rho_d>0$ (hypothesis (2) of §10.5). Suppose $F$ is meromorphic on an open set $D^\ast$ containing the closed coordinate polydisc of radii $|p_j|$, and that $F$ has the common-projection simple-sheet factorisation near $p$. Orient torus angles increasingly. Assume an inner circle $C_-$ about zero of radius less than $|p_d|$ gives a Cauchy torus $T(p')\times C_-$ in the convergence domain.

Let $N$ be a small closed angular patch in $T(p')$ about $p'$ and put $K=\overline{T(p')\setminus N}$. Choose fixed exterior circles $C_+$ and $C_{\mathrm{off}}$ about zero, both of radii greater than $|p_d|$. The products $N\times C_+$ and $K\times C_{\mathrm{off}}$ lie in $D^\ast$ and avoid singularities. The product of $K$ with the closed annulus between $C_-$ and $C_{\mathrm{off}}$ lies in $D^\ast$, with $F$ holomorphic on a neighbourhood of that product. The product of $N$ with the closed annulus between $C_-$ and $C_+$ also lies in $D^\ast$, but poles are allowed inside that annulus.

Define the local contour difference by

$$\chi_r=\frac{1}{(2\pi i)^d}\int_N (z')^{-r'-\mathbf 1}\left(\int_{C_--C_+} F(z',w)w^{-r_d-1}\,dw\right)dz'.$$

For these fixed contours there are a neighbourhood $U$ of $\rho$ in the unit direction set and constants $c,C>0$ such that $|p^r(a_r-\chi_r)|\le C e^{-c\|r\|_1}$ for nonzero power-series indices with $r/\|r\|_1\in U$. For $z'\in N$ at which the sheet roots are distinct, the inner circle difference divided by $2\pi i$ is the negative sum of the residues of $F(z',w)w^{-r_d-1}$ at the poles in the annulus.



## Depends on

- [Inverse roots in a common projection](inverse-roots-in-a-common-projection.md)
- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Log-modulus fibres](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/log-modulus-fibre.md)

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md)
- [Residue theorem for a curve winding once around its inside](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu.md)
- [Exterior circle estimate for a torus integral](exterior-circle-estimate-for-a-torus-integral.md)
- [Contour shift on the off-patch set](contour-shift-on-the-off-patch-set.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.5, standing hypotheses and (10.25), printed pp. 343–344; the contour proof of Lemma 10.57 and the residue normalisation (10.27)–(10.28), printed pp. 345–346; projected Cauchy power as in (10.28), p. 346, with the Cauchy formula (7.7), p. 199. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=345).
