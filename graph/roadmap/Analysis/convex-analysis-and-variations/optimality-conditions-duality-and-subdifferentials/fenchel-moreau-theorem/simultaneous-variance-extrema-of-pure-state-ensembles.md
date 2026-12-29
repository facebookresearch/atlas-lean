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

- [Frame operator](../../../hilbert-spaces/frames-in-hilbert-spaces/frame-operator.md): Parseval frames on $E$, which correspond to ensembles.
- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): eigenbases of $R$ and $Y_A$, and a common eigenbasis of commuting $Y_A,Y_B$.
- [Toeplitz–Hausdorff theorem](../../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md): a basis in which two traceless Hermitian matrices both have zero diagonal.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): every value between the two endpoints is attained.

## Related topics

- [Convex-roof characterization of quantum Fisher information for rank-2 states](../../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-metrology-and-fisher-information/convex-roof-characterization-of-quantum-fisher-information.md): the linked result identifies the one-observable convex roof with one quarter of the quantum Fisher information for rank-two states with zero observable diagonal in the state eigenbasis. The question here is simultaneous optimization for a fixed ensemble, with arbitrary finite support rank.

## Expansion

A good expansion links:

- the correspondence $v_i=\sqrt{p_i}\,R^{-1/2}\psi_i$ between the ensembles of $\rho$ and the Parseval frames of $E$, for finite and countable families;
- the frame identities $\sum_i\|Kv_i\|^2=\|K\|_{\rm HS}^2$ and $\sum_i\langle v_i,Hv_i\rangle=\operatorname{tr}H$ for a Parseval frame $(v_i)$ of $E$;
- the unique Hermitian solution of $RY+YR=2X$ for positive definite $R$ and Hermitian $X$;
- the identities $V_A-L_A=\sum_i\|R^{1/2}(Y_A-a_iI)v_i\|^2$ and $U_A-V_A=\sum_ip_i(a_i-m_A)^2$, where $a_i=\langle\psi_i,A\psi_i\rangle$;
- a common orthonormal eigenbasis for commuting Hermitian matrices (Teschl, Problem 4.5, printed p. 138, poses the general case as an exercise);
- an orthonormal basis in which two traceless Hermitian matrices both have zero diagonal;
- a continuous path of unitaries joining the identity to a given unitary.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectations and pure-state variance; §6.3, Lemma 6.15, (6.28), printed pp. 167–168, for the basis-independent trace.

G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Theorem 1, (5), and its proof in §II (arXiv:1109.2831v5), give attainment of the one-observable maximum. G. Tóth and F. Fröwis, *Uncertainty relations with the variance and the quantum Fisher information based on convex decompositions of density matrices*, Phys. Rev. Research 4 (2022), 013075, §III, (16), (18), (20), p. 3 of arXiv:2109.06893v5, give the finite-dimensional one-observable endpoints; §VII, (122), (124)–(126), p. 11, gives a common maximizing ensemble for two observables and shows this need not exist for three. The exactly rank-sized realisation of intermediate values and of a common maximum, commutation test for common minima, quantitative obstruction, and finite-rank extension to arbitrary Hilbert space with the indicated unbounded observables and countable ensembles are derived here.
