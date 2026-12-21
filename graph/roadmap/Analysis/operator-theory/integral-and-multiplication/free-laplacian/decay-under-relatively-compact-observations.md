# Decay of the absolutely continuous part of unitary evolution under bounded relatively compact observations

Let $A$ be a [self-adjoint](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) operator on a complex [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$ with [spectral resolution](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), let $P^{\mathrm{ac}}$ be the [orthogonal projection](../../../hilbert-spaces/of-complete-space.md) onto its [absolutely continuous subspace](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md) $\mathcal H_{\mathrm{ac}}$ of vectors whose scalar spectral measure is absolutely continuous with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md), and let $K$ be a [bounded linear operator](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $H$ that is relatively compact with respect to $A$, meaning that $K(A + i)^{-1}$ is a [compact operator](../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md) on $H$. Then for every $\psi \in H$,

$$\lim_{t \to \infty} \|K e^{-itA} P^{\mathrm{ac}} \psi\| = 0.$$

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Compact operators as a closed star ideal](../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/of-complete-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Riemann-Lebesgue lemma on $\mathbb{R}^n$](../../../function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md)
- [Compact operators as the closure of finite-rank operators](../../compact-and-fredholm/finite-rank-closure/compact-operator-eq-topological-closure.md)

## Expansion

- Prove that for every $\psi \in \mathcal H_{\mathrm{ac}}$ and every $\phi \in H$, the complex spectral measure $\mu_{\phi, \psi}$ is absolutely continuous with respect to Lebesgue measure on $\mathbb R$ (Teschl, 2014, Section 5.2, p. 151).
- Prove that for every $\psi \in \mathcal H_{\mathrm{ac}}$ and every $\phi \in H$, $\lim_{t \to \infty} \langle \phi, e^{-itA}\psi \rangle = 0$ (Teschl, 2014, Section 5.2, p. 151).
- Prove that $\lim_{t \to \infty} \|K e^{-itA}\psi\| = 0$ for every $\psi \in \mathcal H_{\mathrm{ac}}$ and every finite-rank operator $K$ on $H$ (Teschl, 2014, Section 5.2, proof of Theorem 5.7, p. 152).
- Prove that $\lim_{t \to \infty} \|K e^{-itA}\psi\| = 0$ for every $\psi \in \mathcal H_{\mathrm{ac}}$ and every compact operator $K$ on $H$ (Teschl, 2014, Section 5.2, proof of Theorem 5.7, p. 152).
- Prove that $\mathcal H_{\mathrm{ac}}$ reduces $A$ (Teschl, 2014, Section 3.3, Lemma 3.18, p. 118).
- Prove that for every $\psi \in D(A) \cap \mathcal H_{\mathrm{ac}}$, there exists $\phi \in \mathcal H_{\mathrm{ac}}$ with $\psi = (A - i)^{-1}\phi$ (stated for $\mathcal H_{\mathrm c}$ in Teschl, 2014, Section 5.2, proof of Theorem 5.7, p. 152, "since $\mathcal H_c$ reduces $A$"; the $\mathcal H_{\mathrm{ac}}$ case is the same, with $\mathcal H_{\mathrm{ac}}$ reducing $A$).
- Prove that $K(A - i)^{-1}$ is compact (stated without proof in Teschl, 2014, Section 5.2, after (5.17), p. 152; Teschl's errata correct the proof of Theorem 5.7 on p. 152 to use $K(A - i)^{-1}$).
- Prove that $D(A) \cap \mathcal H_{\mathrm{ac}}$ is dense in $\mathcal H_{\mathrm{ac}}$ (stated without proof in Teschl, 2014, Section 5.2, proof of Theorem 5.7, p. 152).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 5.2, Theorem 5.7, Equation (5.18), pp. 151–152.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), read (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917).
- G. Teschl, errata for *Mathematical Methods in Quantum Mechanics*, 2nd ed., version of 8 September 2026, read (SHA-256 5bdf2bb5505bd47d547aa1d8e8a97f9d0d05361a1bb4f7b17722ec2939425c0f).
