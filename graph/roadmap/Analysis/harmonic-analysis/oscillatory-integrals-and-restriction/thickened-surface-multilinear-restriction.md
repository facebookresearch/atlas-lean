# Thickened-surface formulation of multilinear restriction

**Lemma (Bennett–Carbery–Tao, Lemma 2.2).** Fix the transversal multilinear restriction setup in $\mathbb R^d$, with $d\geq 2$ and parametrized surfaces $\Sigma_j(U_j)$ for $1\leq j\leq d$. For $R\geq 1$, let $A_j^R=\Sigma_j(U_j)+B(0,cR^{-1})$, with a fixed thickness constant $c>0$. Write $\widehat f(\xi)=\int_{\mathbb R^d}e^{i\xi\cdot y}f(y)\,dy$ for the Fourier transform. For $\alpha\geq 0$ and $2d/(d-1)\leq q\leq\infty$, the estimate $R^*(2\times\cdots\times 2\to q;\alpha)$ holds if and only if there is a constant $C$, independent of $R$ and the functions, such that

$$
\left\|\prod_{j=1}^d\widehat f_j\right\|_{L^{q/d}(B(0,R))}
\leq C R^{\alpha-d/2}\prod_{j=1}^d\|f_j\|_{L^2(\mathbb R^d)}
$$

for every $R\geq 1$ and all $L^2$ functions $f_j$ supported in $A_j^R$. At $q=\infty$ the left side is the essential supremum on the ball.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Multilinear restriction estimates with scale loss](multilinear-restriction-scale-loss.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 2, Lemma 2.2 and equation (13), p. 270. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
