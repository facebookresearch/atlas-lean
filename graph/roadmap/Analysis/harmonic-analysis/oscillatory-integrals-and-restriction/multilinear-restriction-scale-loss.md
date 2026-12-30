# Multilinear restriction estimates with scale loss

Fix $d\geq2$ and the parametrized [transversal multilinear restriction setup](transversal-multilinear-restriction-setup.md): compact neighborhoods $U_j$ of the origin in $\mathbb R^{d-1}$, smooth hypersurface parametrizations $\Sigma_j:U_j\to\mathbb R^d$, and [Fourier extension operators](fourier-extension-operator-hypersurface.md) $E_j$, for $1\leq j\leq d$. Let $A,\nu>0$. For $x\in U_j$ let $Y_j(x)=\bigwedge_{k=1}^{d-1}\partial\Sigma_j(x)/\partial x_k$, viewed by duality as a vector in $\mathbb R^d$. Assume the spanning condition $\det(Y_1(x^{(1)}),\ldots,Y_d(x^{(d)}))\geq\nu$ for all $x^{(1)}\in U_1,\ldots,x^{(d)}\in U_d$, and the smoothness condition $\|\Sigma_j\|_{C^2(U_j)}\leq A$ for $1\leq j\leq d$.

Let $p,p'\in[1,\infty]$ satisfy $1/p+1/p'=1$, with $1/\infty=0$. Let $\alpha\geq0$ and $2d/(d-1)\leq q\leq\infty$ satisfy $p'\leq(d-1)q/d$. The notation

$$
R^*(p\times\cdots\times p\to q;\alpha)
$$

means that there exists $C>0$, depending only on $A,\nu,\alpha,d,p,q$, such that for every $R\geq1$ and every $g_j\in L^p(U_j)$, including zero functions,

$$
\left\|\prod_{j=1}^d E_jg_j\right\|_{L^{q/d}(B(0,R))}
\leq C R^\alpha\prod_{j=1}^d\|g_j\|_{L^p(U_j)}.
$$

Here $B(0,R)$ is the Euclidean ball centered at zero with radius $R$; the parameter-domain norms and the ball norm use Lebesgue measure. When $q=\infty$, $q/d=\infty$.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
- [Hodge duality between $(d-1)$-vectors and vectors in $\mathbb R^d$](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-of-a-perfect-bilinear-form.md)
- [Restriction of Lebesgue measure to $U_j$ and to $B(0,R)$](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [The input spaces $L^p(U_j)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The $L^{q/d}$ size of the product on $B(0,R)$, including $q/d<1$ and $q=\infty$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)

## Expansion

- Define the Fourier extension $E_jg_j$ for $g_j\in L^p(U_j)$, specifying the phase and the measure of integration in the parameter domain $U_j$.
- Specify the $C^2(U_j)$ norm of $\Sigma_j$, including the convention for derivatives at the boundary of $U_j$.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 2, opening definition of $R^*$; Section 1, hypotheses of the multilinear restriction conjecture. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
