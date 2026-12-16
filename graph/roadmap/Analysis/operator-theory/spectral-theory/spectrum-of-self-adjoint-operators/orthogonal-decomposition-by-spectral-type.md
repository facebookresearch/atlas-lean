# Orthogonal decomposition by spectral type

Let $A$ be self-adjoint on a separable complex Hilbert space $H$. Classify vectors by their scalar spectral measures relative to Lebesgue measure, giving the spaces $H_{\mathrm{ac}}$, $H_{\mathrm{sc}}$ and $H_{\mathrm{pp}}$. Then

$$
H=H_{\mathrm{ac}}\oplus H_{\mathrm{sc}}\oplus H_{\mathrm{pp}}
$$

is an orthogonal direct sum. For $j\in\{\mathrm{ac},\mathrm{sc},\mathrm{pp}\}$ the orthogonal projection onto $H_j$ is $P_A(S_j)$ for a Borel set $S_j$, where $P_A$ is the spectral resolution of $A$. Each $H_j$ reduces $A$. The sets $S_j$ can be taken to be disjoint carriers of the corresponding three parts of a maximal spectral measure $\nu$ of $A$: the $j$-part of $\nu$ gives zero mass to $\mathbb R\setminus S_j$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](spectral-subspaces-of-the-three-measure-types.md)
- [Maximal spectral vectors and measures](maximal-spectral-vectors.md)
- [Reducing subspace of a partially defined operator](reducing-subspace-of-a-partially-defined-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md)
- [Finite complex coefficient measure of a PVM](../../../not-yet-classified/scalar-measure/scalar-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/of-complete-space.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Lebesgue decomposition of a measure](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Existence of a maximal spectral vector](existence-of-a-maximal-spectral-vector.md)
- [Coefficient measures of coordinate multiplication](coefficient-measures-of-coordinate-multiplication.md)
- [Spectral type decomposition of coordinate multiplication](spectral-type-decomposition-of-coordinate-multiplication.md)

## Expansion

- Prove that for a self-adjoint operator $A$ on a separable complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$ there are at most countably many unit vectors $\psi_n$ such that $H$ is the orthogonal direct sum of the closed cyclic subspaces $H_{\psi_n}=\overline{\{f(A)\psi_n: f \text{ bounded Borel}\}}$ (Teschl, 2014, Lemma 3.4, (3.39), p. 106).
- Prove that there is a unitary $U:H\to\bigoplus_n L^2(\mathbb R,\mu_{\psi_n})$ with $U\,f(A)=f\,U$ for every bounded Borel function $f$ (Teschl, 2014, Lemma 3.4, (3.40)–(3.41), p. 106).
- Prove that for $u=\sum_n u_n$ with $u_n\in H_{\psi_n}$ and $f_n=Uu_n$, $\mu_u=\sum_n|f_n|^2\mu_{\psi_n}$ (Teschl, 2014, proof of Lemma 3.18, p. 119).
- Prove that the $j$-part of $\mu_u$ is $\sum_n|f_n|^2\mu_{\psi_n,j}$ for $j\in\{\mathrm{ac},\mathrm{sc},\mathrm{pp}\}$ (Teschl, 2014, proof of Lemma 3.18, p. 119).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §1.2, p. 48 (separability convention); §3.2, (3.74)–(3.77), pp. 114–115; §3.3, Lemma 3.18, pp. 118–119.
