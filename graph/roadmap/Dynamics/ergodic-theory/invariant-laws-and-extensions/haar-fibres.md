# Haar fibres over a measured base

Let $T$ be measurable on $(X,\mathcal B)$ and preserve a σ-finite measure $\mu$. A measurable map $c:X\to G$ into a second-countable locally compact Hausdorff group specifies how to move a second coordinate over each step of $T$: put $F(x,z)=(Tx,c(x)z)$. Give $G$ its Borel sets and a left Haar measure $m$. Preservation of the product measure needs neither compactness nor ergodicity. For the circle and compact extensions below, take $\mu$ to be a probability and $m$ to be normalized Haar probability. Ergodicity then asks whether the two coordinates together carry a nonconstant invariant observable.

## Expansion

- The skew product $F$ is measurable for $\mathcal B\otimes\mathcal B(G)$ and preserves $\mu\otimes m$. Second countability makes group multiplication product-Borel measurable and makes $m$ σ-finite; integrating a nonnegative test first over $z$ removes the left translation. For $n\ge1$ the multiplier is $c(T^{n-1}x)\cdots c(Tx)c(x)$, or $\sum_{j=0}^{n-1}c(T^jx)$ in additive abelian notation. Projection always gives a measurable surjection intertwining the maps. With compact $G$ and normalized Haar it pushes the product to $\mu$, giving a probability factor when $\mu$ is a probability. If $m(G)=\infty$, every set of positive base measure has preimage of infinite measure; that projection does not preserve a base probability.
- Take $G=\mathbb T=\mathbb R/\mathbb Z$ additively, and write $e(t)=\exp(2\pi i t)$. If $h\in L^2(\mu\otimes m)$ is invariant, its fibre coefficient $h_j(x)=\int h(x,z)e(-jz)\,dm(z)$ satisfies $h_j(Tx)e(jc(x))=h_j(x)$ a.e. On an ergodic base, $h_0$ is constant and $|h_j|$ is constant a.e. for each $j$.
- On an ergodic base the circle extension fails to be ergodic exactly when $jc=b\circ T-b$ in $\mathbb T$ a.e. for some nonzero integer $j$ and measurable $b:X\to\mathbb T$. The obstruction gives the nonconstant invariant $e(jz-b(x))$; conversely a nonconstant invariant has a nonzero coefficient at some $j\ne0$, whose normalized conjugate gives $e(b)$.
- Suppose $X$ and $G$ are compact metrizable, $X$ is nonempty, $m$ is normalized Haar, $T,c$ are continuous, and $T$ has unique invariant probability $\mu$. If $F$ is ergodic for $\mu\otimes m$, this is the **only** invariant probability for $F$. Any competing law projects to $\mu$. Averaging its right translates in the fibre over Haar gives $\mu\otimes m$; the translates are invariant, so extremality of the ergodic product law forces almost every translate, and hence the original law, to equal it.
- Let $A$ be a lower triangular $d\times d$ integer matrix with ones on its diagonal and $a_{j,j-1}\ne0$ for every $2\le j\le d$. For irrational $\alpha$, $x\mapsto Ax+(\alpha,0,\ldots,0)$ on $\mathbb T^d$ has Haar probability as its only invariant law. The case $d=1$ is irrational rotation. The [successive unit-shear case](successive-unit-shear-unique-law.md) includes $d=2$, $a_{21}=1$, giving $(x,z)\mapsto(x+\alpha,z+x)$. In the general induction on $d$, any invariant law projects to Haar on the first $d-1$ coordinates. For a character of frequency $k$ with $k_d\ne0$, the frequency of its $n$th pullback is $(A^{\mathsf T})^n k$. Its last entry is $k_d$ and its preceding entry is $k_{d-1}+n a_{d,d-1}k_d$. Quotients of distinct pullbacks are therefore phases times nonconstant base characters. The pullbacks are orthonormal in the invariant law, yet have the same integral; Bessel's inequality against the constant one forces that integral to vanish. The base marginal gives the integrals of the remaining characters. These integrals agree with Haar's, so [Fourier determination of torus measures](torus-measures-by-fourier.md) identifies the law.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Uniqueness of the base law and torus translations](common-laws-and-uniform-averages.md)

## Proof depends on


- [Invariant functions and ergodicity](../../not-yet-classified/ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)
- [Fourier uniqueness for square-integrable circle observables](../../../Analysis/harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Density of separating character algebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Fourier coefficients determine finite torus measures](torus-measures-by-fourier.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, E.19(1–3), pp. 69–70 and 77–78; Prop. 2.1(5), pp. 39–40 ([extremality of ergodic laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Extreme.lean#L111-L113)); Prop. 4.8, pp. 107–108 (successive coordinate shears); E.29(1–3), p. 112. The hints on p. 114 skip part (2); averaging right translates proves it using ergodicity of the product law. For the general matrix in part (3), the first subdiagonal gives the distinct base frequencies in the orthogonality argument of Prop. 4.8.
- Paris-Saclay M2, [TD 2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), 2024–25, ex. 5(1–2), p. 1; Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Prop. 5.3, pp. 40–41 (triangular example).
