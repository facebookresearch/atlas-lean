# Small-ball averaging of multilinear restriction

**Lemma (Bennett–Carbery–Tao, proof of Proposition 2.1).** Fix the transversal multilinear restriction setup in $\mathbb R^d$, with $d\geq 2$, and assume $R^*(2\times\cdots\times 2\to q;\alpha)$ for $\alpha\geq 0$ and $2d/(d-1)\leq q\leq\infty$. Use the Fourier transform with phase $e^{i\xi\cdot y}$. Fix a real smooth compactly supported bump $\phi$ whose Fourier transform is nonnegative and bounded below by a positive constant on $B(0,1)$. For $R\geq 1$, set $s=R^{1/2}$ and define $\phi_{x,s}(y)=e^{-ix\cdot y}s^d\phi(sy)$ for $x,y\in\mathbb R^d$. Define the measure $dm_R(x)=R^{-d/2}\,dx$ on $B(0,R)$. For all $L^2$ functions $f_j$ supported in the thickened surfaces $A_j^R=\Sigma_j(U_j)+B(0,cR^{-1})$, with fixed $c>0$, one has

$$
\left\|\prod_{j=1}^d\widehat f_j\right\|_{L^{q/d}(B(0,R))}
\leq C R^{\alpha/2-d/4}
\left\|x\mapsto\prod_{j=1}^d\|f_j*\phi_{x,s}\|_{L^2(\mathbb R^d)}\right\|_{L^{q/d}(B(0,R),m_R)}.
$$

The constant is independent of $R$ and the functions $f_j$. At $q=\infty$ both Lebesgue norms with exponent $q/d$ are essential suprema. The estimate averages the thickened-surface restriction bound on balls of radius $s$ over their centers $x$.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Multilinear restriction estimates with scale loss](multilinear-restriction-scale-loss.md)

## Proof depends on

- [Thickened-surface formulation of multilinear restriction](thickened-surface-multilinear-restriction.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 2, proof of Proposition 2.1, equations (14)–(15), pp. 270–271. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
