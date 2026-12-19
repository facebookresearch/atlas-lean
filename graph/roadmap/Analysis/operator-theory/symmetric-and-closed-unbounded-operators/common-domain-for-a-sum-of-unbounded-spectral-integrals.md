# Common domain for a sum of unbounded spectral integrals

Let $P$ be a projection-valued measure on the Borel subsets of $\mathbb R$ acting on a separable complex Hilbert space $H$. For $x\in H$ write $\mu_x(E)=\|P(E)x\|^2$. For a complex Borel symbol $h:\mathbb R\to\mathbb C$, set $D_h=\{x\in H:\int |h|^2\,d\mu_x<\infty\}$ and $h_n=h\,\mathbf 1_{\{|h|\le n\}}$. For $x\in D_h$ define $T_hx=\lim_{n\to\infty}(\int h_n\,dP)x$ in the Hilbert norm, using bounded spectral integration inside the limit.

Let $f,g:\mathbb R\to\mathbb C$ be Borel and $\alpha,\beta\in\mathbb C$. In the algebraic sum $\alpha T_f+\beta T_g$ each scalar multiple retains the domain of its operator, even if that scalar is zero. Then

$$D(\alpha T_f+\beta T_g)=D_f\cap D_g=D_{|f|+|g|},\qquad \alpha T_f+\beta T_g\ \subseteq\ T_{\alpha f+\beta g}.$$

The inclusion means equality of the two actions on the common domain, not equality of their maximal domains.

## Depends on

- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the scalar measure used in each domain test is the diagonal coefficient measure of the given projections.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the bounded operators $\int h_n\,dP$ whose limit defines $T_h$.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the symbol must be square integrable for the measure of the particular input vector, not for one fixed background measure.
- [Sum of two partial semilinear maps](../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/operator-sum-on-the-common-domain.md): the sum is formed only where both constituent operators are defined.

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): bounded multiplicativity, adjoints and the coefficient identity give $\|T_kx\|^2=\int |k|^2\,d\mu_x$ for bounded complex $k$. Thus bounded truncations of an unbounded complex symbol converge on its square-integrability domain, just as for real symbols.
- [Contractive linear map of bounded spectral integration](../spectral-theory/spectral-measures-and-integrals/integral/spectral-integral-clm.md): use bounded linearity for both symbols on the same sets $E_n=\{|f|+|g|\le n\}$. The integral of the truncated linear combination is the corresponding vector sum.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $|f|^2+|g|^2\le(|f|+|g|)^2\le2(|f|^2+|g|^2)$ identifies the common domain. On it, the squared tails of $f$, $g$ and $\alpha f+\beta g$ outside $E_n$ tend to zero in integral. Taking norm limits gives the inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30) and the linear-combination clause (3.32), p. 104, including the common-cutoff proof at the foot of the page. The complex-symbol domain, cutoff and norm limit are (3.26)–(3.28), p. 103.
- Pinned mathlib4: [`LinearPMap.smul_domain`, `LinearPMap.add_domain` and `LinearPMap.add_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearPMap.lean#L428-L482), for the partial-operator domain conventions, not the spectral inclusion.
