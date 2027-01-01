# Optimal positive filters between density operators

Let $\rho,\sigma$ be positive trace-class operators of trace one on the same separable complex Hilbert space $H$. A positive filter is a bounded operator $0\le K\le I$. Its output before normalization is $K\rho K$. We seek the largest $p$ for which $K\rho K=p\sigma$, so $p$ is the trace of the output. No extra unitary after filtering is allowed.

Set $R=\rho^{1/2}$, $S=\sigma^{1/2}$ and $C=(R\sigma R)^{1/2}$. Write $RS=CU$ in left polar form: the partial isometry $U$ is zero on $\ker(RS)$, and its final projection is the projection onto $M=\overline{\operatorname{ran} C}$. Put $F=SU^*$. A bounded positive solution of $X\rho X=\sigma$ exists exactly when

$$\ker(RS)=\ker S,\qquad F^*F\le\gamma C\quad\text{for some finite }\gamma\ge0.$$

The kernel test means that $R$ is injective on the actual range of $S$; one must not replace this range by its closure. When both tests hold, take the **least** such $\gamma$ and define $D:M\to H$ by continuous extension of $D(C^{1/2}y)=Fy$. Then $X_0=DD^*$ is the least solution in operator order, $\|X_0\|=\gamma$, and all bounded positive solutions are

$$ X=X_0+Z,\qquad Z\ge0\text{ bounded},\qquad Z|_{(\ker\rho)^\perp}=0.$$

The optimal probability is $p_*=\gamma^{-2}$ if the tests hold, and zero otherwise. The optimum is attained. When $p_*>0$, all optimal filters are $K=(X_0+Z)/\gamma$ from this list with $X_0+Z\le\gamma I$. There is no closed-range assumption, and the formulas require no unbounded operator inverses.

For a faithful input ($\ker\rho=0$), feasibility simplifies to $C\le\gamma\rho$ for some finite $\gamma$. The solution is unique, and the least such $\gamma$ again gives its norm. For a pure target $\sigma=P_w$, the projection onto a unit vector $w$, one always has $p_*=\langle w,\rho w\rangle$. Finally, in infinite dimension $p_*$ need not be continuous in the target trace norm even at $\sigma=\rho$ with faithful input and faithful approximating targets.

## Depends on

- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): a density operator here is positive with finite trace equal to one. Its trace norm is the sum of its singular values, not the operator norm used for $X_0$.
- [Positive elements are the squares of positive elements](nonneg-iff-exists-nonneg-and-eq-mul-self.md): gives the positive square roots $R$, $S$, $C$ and $C^{1/2}$.
- [Positive square roots are unique](mul-self-eq-mul-self-iff.md): makes $\rho^{1/2}$, $\sigma^{1/2}$, $(R\sigma R)^{1/2}$ and $C^{1/2}$ well defined.
- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): for the adjoints $U^*$, $F^*$ and $D^*$.
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): for the left polar form $RS=CU$ of the bounded operator $RS$, with its partial isometry and final projection.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): for the pure target $P_w$.
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md): in finite dimensions these are the usual density matrices, and a pure target is the projection onto the line of a unit vector.

## Proof depends on

- [Douglas' lemma: majorization gives a norm-bounded factor](../../../operator-theory/bounded-operators/douglas-factorization-lemma/exists-factorization-of-majorization.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Expansion

A good expansion links:

- The forced action: every bounded positive solution $X$ of $X\rho X=\sigma$ satisfies $RXR=C$ and $XR=F$.
- The feasibility criterion: a bounded positive solution exists exactly when $\ker(RS)=\ker S$ and $F^*F\le\gamma C$ for some finite $\gamma\ge0$.
- The least solution: $X_0=DD^*$ is a solution, lies below every solution, and has norm the least such $\gamma$.
- The description of all bounded positive solutions as $X_0+Z$ with $Z\ge0$ bounded and zero on $(\ker\rho)^\perp$.
- The optimal filtering probability $p_*=\gamma^{-2}$ (zero when a test fails), its attainment, and the list of optimal filters.
- The faithful-input criterion $C\le\gamma\rho$, with uniqueness of the solution and its norm.
- The pure-target formula $p_*=\langle w,\rho w\rangle$.
- An example where a bounded positive solution exists but $R$ is not injective on the closure of the range of $S$.
- The example of faithful targets $\sigma_n\to\rho$ in trace norm with $p_*(\rho,\sigma_n)\to0$.
- Unique norm-preserving extension of a bounded linear map from a dense subspace of a Hilbert space.
- The identity $\|DD^*\|=\|D\|^2$ for a bounded operator $D$ between Hilbert spaces.
- [Douglas' lemma: majorization gives a norm-bounded factor](../../../operator-theory/bounded-operators/douglas-factorization-lemma/exists-factorization-of-majorization.md)
- [Adjoint preserves the operator norm](../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), §4.3, Theorem 4.10, (4.34)–(4.35), printed p. 139, for polar decomposition and the initial and final projections. The main result is derived here.
