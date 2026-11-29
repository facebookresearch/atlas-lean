# Haar fibres over a measured base

Let $T$ preserve a probability $\mu$ on a measurable space $X$. A measurable map $c:X\to G$ into a compact metrizable group specifies how to move a second coordinate over each step of $T$: put $F(x,z)=(Tx,c(x)z)$. Use normalized Haar measure $m$ on $G$. Preservation of $\mu\otimes m$ needs no ergodicity. Ergodicity asks a different question: can the two coordinates together carry an observable which is unchanged at every step?

## Expansion

- The skew product is measurable for the product σ-algebra, preserves $\mu\otimes m$, and projects to $(X,\mu,T)$. Its $n$-step multiplier for $n\ge1$ is $c(T^{n-1}x)\cdots c(Tx)c(x)$, with the latest factor on the left. Integration in the fibre first removes this translation.
- Take $G=\mathbb T=\mathbb R/\mathbb Z$ additively, and write $e(t)=\exp(2\pi i t)$. If $h\in L^2(\mu\otimes m)$ is invariant, its fibre coefficient $h_j(x)=\int h(x,z)e(-jz)\,dm(z)$ satisfies $h_j(Tx)e(jc(x))=h_j(x)$ a.e. On an ergodic base, $h_0$ is constant and $|h_j|$ is constant a.e. for each $j$.
- On an ergodic base the circle extension fails to be ergodic exactly when $jc=b\circ T-b$ in $\mathbb T$ a.e. for some nonzero integer $j$ and measurable $b:X\to\mathbb T$. The obstruction gives the nonconstant invariant $e(jz-b(x))$; conversely a nonconstant invariant has a nonzero coefficient at some $j\ne0$, whose normalized conjugate gives $e(b)$.
- If $X$ is nonempty compact metric, $T,c$ are continuous and $T$ has unique invariant law $\mu$, ergodicity of $\mu\otimes m$ for $F$ implies it is the **only** invariant probability for $F$. Any competing law projects to $\mu$. Averaging its right translates in the fibre over Haar gives $\mu\otimes m$; the translates are invariant, so extremality of the ergodic product law forces almost every translate, and hence the original law, to equal it.
- On $\mathbb T^2$ the skew translation $(x,z)\mapsto(x+\alpha,z+x)$ for irrational $\alpha$ has only Haar probability as invariant law. The first marginal must be Haar. For a character of nonzero vertical frequency, its iterates are orthogonal under any invariant law: the quotient of two distinct iterates is a phase times a nonconstant horizontal character. Bessel's inequality then forces its invariant integral to vanish.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Uniqueness of the base law and torus translations](common-laws-and-uniform-averages.md)

## Proof depends on

- [Invariant functions and ergodicity](../../not-yet-classified/ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)
- [Fourier uniqueness for square-integrable circle observables](../../../Analysis/harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Density of separating character algebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, E.19(1–3), pp. 69–70 and 77–78; Prop. 2.1(5), pp. 39–40 ([extremality of ergodic laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Extreme.lean#L111-L113)); Prop. 4.8, pp. 107–108 (triangular translations); E.29(1–3), p. 112 (continuous compact extensions). The hints on p. 114 skip part (2); averaging right translates proves it using ergodicity of the product law, not merely of the base.
- Paris-Saclay M2, [TD 2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), 2024–25, ex. 5(1–2), p. 1; Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Prop. 5.3, pp. 40–41 (triangular example).
