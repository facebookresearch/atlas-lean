# Ensemble-average variance of a finite-rank state against its two extremes

Let $H$ be a complex Hilbert space, $\rho$ a positive trace-one operator on $H$ of finite rank $r$, $E=\operatorname{ran}\rho$, $P$ the orthogonal projection onto $E$ and $R=\rho|_E>0$. Let $A$ be a self-adjoint operator on $H$ with $E\subset D(A)$. Inner products are linear in the second argument. Put $A_E=PA|_E$, $X_A=R^{1/2}A_ER^{1/2}$, $m_A=\operatorname{tr}X_A$, $M_A=\|(A|_E)R^{1/2}\|_{\rm HS}^2$, let $Y_A$ be the unique solution of $RY_A+Y_AR=2X_A$ on $E$, and put $L_A=M_A-\operatorname{tr}(RY_A^2)$ and $U_A=M_A-m_A^2$.

For an ensemble $(p_i,\psi_i)$ of $\rho$ (a finite or countable family with $p_i>0$, $\sum_ip_i=1$, unit vectors $\psi_i$ and $\rho=\sum_ip_i\psi_i\psi_i^*$ pointwise) let $v_i=\sqrt{p_i}\,R^{-1/2}\psi_i$ and $a_i=\langle\psi_i,A\psi_i\rangle$, which is real. Then $a_i=\langle v_i,X_Av_i\rangle/p_i$ and $\sum_ip_ia_i=m_A$; the ensemble average

$$
V_A=\sum_ip_i\bigl(\|A\psi_i\|^2-a_i^2\bigr)
$$

is a convergent series of nonnegative terms, $V_A=M_A-\sum_ip_ia_i^2$, and

$$
V_A-L_A=\sum_i\bigl\|R^{1/2}(Y_A-a_iI)v_i\bigr\|^2,\qquad U_A-V_A=\sum_ip_i(a_i-m_A)^2 .
$$

Hence $L_A\le V_A\le U_A$; $V_A=L_A$ exactly when every $v_i$ is an eigenvector of $Y_A$ with eigenvalue $a_i$, and $V_A=U_A$ exactly when $a_i=m_A$ for every $i$.

## Depends on

- [Pure-state ensembles of a finite-rank density operator correspond to Parseval frames of its range](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/pure-state-ensembles-of-a-finite-rank-density-operator-and-parseval-frames.md): ensembles of $\rho$ and their correspondence $v_i=\sqrt{p_i}R^{-1/2}\psi_i$ with Parseval frames of $E$.
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md): density operators and ensembles.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): self-adjoint, possibly unbounded $A$ and its domain.
- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): the traces.
- [Hilbert–Schmidt operators](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/README.md): the Hilbert–Schmidt norm in $M_A$.
- [The equation RY + YR = 2X with R positive definite has a unique solution, and it is Hermitian](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/sylvester-and-lyapunov-matrix-equations/unique-hermitian-solution-of-ry-plus-yr-for-positive-definite-r.md): the definition of $Y_A$.

## Proof depends on

- [Square root by the continuous functional calculus](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md): the positive square root $R^{1/2}$.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): symmetry of a self-adjoint operator on its domain.
- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): adjoints of operators on $E$.
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md): the trace of a product in either order.
- [Linear maps on finite-dimensional spaces are continuous](../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md): linear maps on a finite-dimensional space are bounded.
- [Parseval frames of a finite-dimensional space compute Hilbert–Schmidt norms and traces](../../../hilbert-spaces/frames-in-hilbert-spaces/parseval-frames-of-a-finite-dimensional-space-compute-hilbert-schmidt-norms-and-traces.md): the frame sums for Hilbert–Schmidt norms and traces.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the Cauchy–Schwarz inequality.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
