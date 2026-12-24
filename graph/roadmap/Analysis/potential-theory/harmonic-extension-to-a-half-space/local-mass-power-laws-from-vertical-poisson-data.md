# A symmetric local mass law is equivalent to a vertical Poisson asymptotic

Let $\mu$ be a finite positive Borel measure on $\mathbb R$, $x\in\mathbb R$, and $F(z)=\int (t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$. For $0<\alpha<2$ put $k_\alpha=\pi\alpha/(2\sin(\pi\alpha/2))$. For each finite $C\ge0$,

$$
 \lim_{r\downarrow0}\frac{\mu([x-r,x+r])}{r^\alpha}=C
 \quad\Longleftrightarrow\quad
 \lim_{y\downarrow0}y^{1-\alpha}\operatorname{Im}F(x+iy)=k_\alpha C.
$$

Thus exact measurements along a single vertical line determine the coefficient of a *symmetric* local mass power law. No density near $x$ is assumed; these measurements do not distinguish how mass at distance $r$ is divided between the two sides of $x$.

## Depends on

- [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- The layer-cake form of $y^{1-\alpha}\operatorname{Im}F(x+iy)$ as an integral of the symmetric masses $\mu([x-ys,x+ys])$ against $2s(1+s^2)^{-2}\,ds$ (no page yet).
- The integral $\int_0^\infty s^{\alpha-1}(1+s^2)^{-1}\,ds=\pi/(2\sin(\pi\alpha/2))$ for $0<\alpha<2$ (no page yet).
- The Tauberian converse: convergence of the rescaled measures on $[0,1]$ against all continuous functions, from convergence against the test functions $q\mapsto1/(1+hq)$, $h>-1$ (no page yet).
- [Green's function and Poisson kernel of a half-space](../green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=137), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.26 and its proof, printed pp. 125–126, for the setting: the Borel transform of a measure, read along a vertical line and compared with the masses of symmetric intervals. Theorem 3.26 and Appendix A.10, (A.72)–(A.73), printed p. 334, also give the forward implication at $\alpha=1$: a symmetric mass asymptotic $Cr$ gives the Poisson limit $\pi C/2$. The general exponent, its constant $k_\alpha$ and the converse are derived here.
