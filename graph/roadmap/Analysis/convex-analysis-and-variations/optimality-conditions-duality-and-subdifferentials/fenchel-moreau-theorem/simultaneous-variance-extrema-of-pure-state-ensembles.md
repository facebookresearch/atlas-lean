# Simultaneous variance extrema of pure-state ensembles

Let $\rho$ be a positive trace-one operator of finite rank $r$ on a complex Hilbert space, let $E=\operatorname{ran}\rho$, let $P$ project orthogonally onto $E$, and put $R=\rho|_E>0$. An ensemble is a finite or countable decomposition $\rho=\sum_i p_i\psi_i\psi_i^*$ with $p_i>0$ and $\|\psi_i\|=1$. For a self-adjoint observable $A$ assume $E\subset D(A)$; it need not preserve $E$ or be bounded on the ambient space. Write $V_A$ for the ensemble average of $\|A\psi_i\|^2-\langle\psi_i,A\psi_i\rangle^2$, **not** the variance taken after mixing. Inner products are linear in the second argument.

Set $A_E=PA|_E$, $X_A=R^{1/2}A_E R^{1/2}$, $m_A=\operatorname{tr}X_A$, and $M_A=\|(A|_E)R^{1/2}\|_{\rm HS}^2$. Define the Hermitian matrix $Y_A$ on $E$ by

$$ RY_A+Y_A R=2X_A.$$

The interval of attainable values of $V_A$ is $[L_A,U_A]$, where

$$ L_A=M_A-\operatorname{tr}(R Y_A^2),\qquad U_A=M_A-m_A^2.$$

Every point of the interval is realized by exactly $r$ pure states, the smallest possible ensemble size. The following statements concern **which ensembles** give the endpoints for more than one observable.

- A common minimizing ensemble for $A,B$ exists if and only if $[Y_A,Y_B]=0$. Write $\Delta_A$ for the spectral diameter of $Y_A$, and likewise for $B$. Every ensemble satisfies the quantitative obstruction

$$ (V_A-L_A)+(V_B-L_B)\ \ge\ \frac{\lambda_{\min}(R)\,\|[Y_A,Y_B]\|_{\rm HS}^2}{\Delta_A^2+\Delta_B^2}.$$

Interpret the right side as zero if both diameters vanish. The criterion uses the two transformed compressions, not an ambient commutator of possibly unbounded operators.
- For any two observables there is always a common **maximizing** ensemble with $r$ members. This is false in general for three observables, even without a cardinality restriction. When two minima are compatible, $r$ members suffice there too.

Only the common finite-dimensional domain condition $E\subset D(A)\cap D(B)$ is required; no products of the unbounded observables are taken.

## Depends on

- [Density matrices and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md): the density operator $\rho$ and its pure-state ensembles.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): self-adjoint, possibly unbounded observables and their domains.
- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): the trace in $m_A$, $\operatorname{tr}(RY_A^2)$ and the trace-one condition.
- [Hilbert–Schmidt operators](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/README.md): the Hilbert–Schmidt norm in $M_A$ and in the commutator bound.

## Proof depends on

- [Pure-state ensembles of a finite-rank density operator correspond to Parseval frames of its range](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/pure-state-ensembles-of-a-finite-rank-density-operator-and-parseval-frames.md): ensembles of $\rho$ correspond to Parseval frames of $E$ through $v_i=\sqrt{p_i}R^{-1/2}\psi_i$, and every ensemble has at least $r$ members.
- [The equation RY + YR = 2X with R positive definite has a unique solution, and it is Hermitian](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/sylvester-and-lyapunov-matrix-equations/unique-hermitian-solution-of-ry-plus-yr-for-positive-definite-r.md): $Y_A$ is well defined and Hermitian.
- [Ensemble-average variance of a finite-rank state against its two extremes](ensemble-average-variance-against-its-two-extremes.md): the two identities, the bounds $L_A\le V_A\le U_A$ and the equality cases.
- [Simultaneous diagonalization theorem](../../../../QuantumInformation/not-yet-classified/part-01/commute-iff-exists-orthonormal-basis-for.md): commuting Hermitian $Y_A,Y_B$ have a common orthonormal eigenbasis, and conversely.
- Two traceless Hermitian complex matrices of the same size are both made zero on the diagonal by one unitary (the library declaration `Matrix.exists_unitary_simultaneously_hollow`).
- [Every unitary of a finite-dimensional complex inner product space is joined to the identity by a continuous path of unitaries](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/unitaries-in-finite-dimension-are-joined-to-the-identity-by-unitary-paths.md): a continuous path from a minimizing to a maximizing orthonormal basis.
- [Linear maps on finite-dimensional spaces are continuous](../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md): along the path, $t\mapsto(A|_E)R^{1/2}u_k(t)$ and $t\mapsto Ru_k(t)$ are continuous.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): norms and, through polarization, inner products are continuous.
- [Polarization identity for a real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): inner products as combinations of norms.
- [Continuity of division-ring operations](../../../../Topology/topological-rings-fields/topological-division-rings/continuity-of-division-ring-operations.md): the quotients $a_k(t)=\langle u_k(t),X_Au_k(t)\rangle/p_k(t)$ are continuous since $p_k(t)>0$.
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): an orthonormal eigenbasis of the Hermitian $Y_A$, which minimizes $V_A$.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): every value between the two endpoints is attained.

## Related topics

- [Convex-roof characterization of quantum Fisher information for rank-2 states](../../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-metrology-and-fisher-information/convex-roof-characterization-of-quantum-fisher-information.md): the linked result identifies the one-observable convex roof with one quarter of the quantum Fisher information for rank-two states with zero observable diagonal in the state eigenbasis. The question here is simultaneous optimization for a fixed ensemble, with arbitrary finite support rank.

## Expansion

- Link a page for the quantitative obstruction $(V_A-L_A)+(V_B-L_B)\ge\lambda_{\min}(R)\|[Y_A,Y_B]\|_{\rm HS}^2/(\Delta_A^2+\Delta_B^2)$ for every ensemble.
- Link a page for an example of three observables without a common maximizing ensemble, and check the two- and three-observable maximum statements against G. Tóth and F. Fröwis, Phys. Rev. Research 4 (2022), 013075, §VII, (122), (124)–(126), p. 11 of arXiv:2109.06893v5.
- Check the expectation and pure-state variance against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (§2.1, (2.5)–(2.6), p. 64)][teschl2014mathematical], and the basis-independent trace against §6.3, Lemma 6.15, (6.28), pp. 167–168.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectations and pure-state variance; §6.3, Lemma 6.15, (6.28), printed pp. 167–168, for the basis-independent trace.

G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Theorem 1, (5), and its proof in §II (arXiv:1109.2831v5), give attainment of the one-observable maximum. G. Tóth and F. Fröwis, *Uncertainty relations with the variance and the quantum Fisher information based on convex decompositions of density matrices*, Phys. Rev. Research 4 (2022), 013075, §III, (16), (18), (20), p. 3 of arXiv:2109.06893v5, give the finite-dimensional one-observable endpoints; §VII, (122), (124)–(126), p. 11, gives a common maximizing ensemble for two observables and shows this need not exist for three. The exactly rank-sized realisation of intermediate values and of a common maximum, commutation test for common minima, quantitative obstruction, and finite-rank extension to arbitrary Hilbert space with the indicated unbounded observables and countable ensembles are derived here.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76
