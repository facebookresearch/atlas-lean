# Half-resolvent test for relative form boundedness

Let $A$ and $B$ be self-adjoint on a separable complex Hilbert space $H$, with $A\ge\gamma I$. Write $Q(A)=D((A-\gamma I)^{1/2})$, $D=|B|^{1/2}$, and $Q(B)=D(D)$. On $Q(B)$ the form of $B$ is $q_B[u]=\langle Du,\operatorname{sgn}(B)Du\rangle$.

The following conditions are equivalent:

1. $B$ is relatively form bounded with respect to $A$: $Q(A)\subseteq Q(B)$ and some $a,b\ge0$ satisfy $|q_B[u]|\le a\|(A-\gamma I)^{1/2}u\|^2+b\|u\|^2$ for every $u\in Q(A)$.
2. $Q(A)\subseteq Q(B)$, with no bound assumed in advance.
3. For one $z$ in the resolvent set of $A$, the composition $D(A-zI)^{-1/2}$ is defined on all of $H$ and is bounded. Equivalently this holds for every such $z$.

Here the half power is taken in the spectral calculus, using a Borel square root of $(\lambda-z)^{-1}$. In particular one may test at a real $z<\gamma$ using the positive square root. The criterion concerns the **form** domain, not the inclusion $D(A)\subseteq D(B)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the two operators are self-adjoint; a composition only acts where its intermediate vector belongs to the domain of the left factor.
- [Lower bound for a symmetric Hilbert-space operator](../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md): the real number $\gamma$ satisfies $\langle u,Au\rangle\ge\gamma\|u\|^2$ on $D(A)$. No lower bound on $B$ is assumed.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability here concerns the ambient Hilbert space.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral calculus supplies the absolute value, nonnegative square roots and the bounded sign of a self-adjoint operator, with the sign zero on its kernel.
- [Spectrum and eigenvalues of a closed operator](../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set $\rho(A)$ of the self-adjoint, hence closed, operator $A$.
- [Spectral form domain and quadratic form of a self-adjoint operator](../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md): the form domain and form of $B$. Since $A\ge\gamma I$, its $Q(A)=D(|A|^{1/2})$ equals $D((A-\gamma I)^{1/2})$.
- [Representation of a densely defined closed nonnegative form](../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the nonnegative form associated to $A-\gamma I$ has domain $D((A-\gamma I)^{1/2})$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in multiplication coordinates, $(A-zI)^{-1/2}$ maps $H$ onto $Q(A)$: the weights $|\lambda-z|$ and $1+\lambda-\gamma$ are comparable on the spectrum. Thus domain inclusion makes every tested composition everywhere defined.
- [Open mapping theorem for Fréchet spaces](../../banach-spaces/duality-and-weak-topologies/f-spaces/open-mapping-frechet.md): use its closed-graph criterion. The right factor is bounded and $D=|B|^{1/2}$ is closed, so their everywhere-defined composition is bounded.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the sign operator is a contraction, so $|q_B[u]|\le\|Du\|^2$. A bound for the composition at a real shift below $\gamma$ therefore bounds the perturbing form.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=189), second edition, AMS Graduate Studies in Mathematics 157, §6.5, definition (6.41) on p. 174, (6.46)–(6.47), Lemma 6.28 and its proof on p. 177; see also §3.1, (3.52)–(3.53), p. 109, for the form of a self-adjoint operator. The closedness of a closed operator composed on the right with a bounded operator is posed as an exercise in Problem 2.9, p. 76; the proof of Lemma 6.28 uses this fact and the closed graph theorem.
