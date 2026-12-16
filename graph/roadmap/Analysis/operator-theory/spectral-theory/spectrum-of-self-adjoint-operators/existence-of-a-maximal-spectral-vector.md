# Existence of a maximal spectral vector

If $A$ is a self-adjoint operator on a separable complex Hilbert space $H$, then there is a vector $v\in H$ whose scalar spectral measure dominates every vector spectral measure in the sense of absolute continuity:

$$
\mu_u\ll\mu_v\qquad\text{for all }u\in H.
$$

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Maximal spectral vectors and measures](maximal-spectral-vectors.md)
- [Finite complex coefficient measure of a PVM](../../../not-yet-classified/scalar-measure/scalar-measure.md)
- [Absolute continuity of a vector measure with respect to another](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md)

## Proof depends on

- [Coefficient measures of coordinate multiplication](coefficient-measures-of-coordinate-multiplication.md)

## Expansion

- Prove that for a self-adjoint operator $A$ on a separable complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$ there are at most countably many unit vectors $\psi_n$ such that $H$ is the orthogonal direct sum of the closed cyclic subspaces $H_{\psi_n}=\overline{\{f(A)\psi_n: f \text{ bounded Borel}\}}$ (Teschl, 2014, Lemma 3.4, (3.39), p. 106).
- Prove that there is a unitary $U:H\to\bigoplus_n L^2(\mathbb R,\mu_{\psi_n})$ with $U\,f(A)=f\,U$ for every bounded Borel function $f$ (Teschl, 2014, Lemma 3.4, (3.40)–(3.41), p. 106).
- Prove that every $u\in H$ is $\sum_n f_n(A)\psi_n$ with $f_n\in L^2(\mathbb R,\mu_{\psi_n})$ and $\mu_u=\sum_n|f_n|^2\mu_{\psi_n}$ (Teschl, 2014, proof of Lemma 3.15, p. 118).
- Prove that for nonzero $\varepsilon_n$ with $\sum_n|\varepsilon_n|^2=1$ the vector $v=\sum_n\varepsilon_n\psi_n$ has $\mu_v=\sum_n|\varepsilon_n|^2\mu_{\psi_n}$ (Teschl, 2014, proof of Lemma 3.15, p. 118).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §1.2, p. 48 (separability convention); §3.3, Lemma 3.15, pp. 117–118.
