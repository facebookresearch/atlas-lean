# Images of size greater than two of minimal value set polynomials over a finite field

Write $E=\mathbb F_q$, with $q=p^n$, $p$ prime and $n\ge 1$. For $f\in E[X]$ of positive degree $d$, its value set is $V_f=\{f(x):x\in E\}$. The polynomial is a **minimal value set polynomial** if $|V_f|=\lceil q/d\rceil$; here $d$ is the degree of the polynomial itself. For a nonempty $S\subseteq E$, write $\mathcal P(S,q)$ for the set of these polynomials with $V_f=S$. For a subset $U$ of $E$ and a positive integer $v$, write $U^v=\{u^v:u\in U\}$ for its image under a single power map (Definition 2.1).

**Borges–Reis, Theorem 2.2.** Let $S\subseteq E$ have more than two elements. Then $\mathcal P(S,q)$ is nonempty if and only if there exist all of the following:

- a scalar $a\in E^\times$ and a translate $b\in E$;
- a subfield $\mathbb F_{p^k}\subseteq E$ with $k\ge1$, and an $\mathbb F_{p^k}$-linear subspace $U\subseteq E$ containing $1$;
- a positive divisor $v$ of $p^k-1$;

such that

$$S=aU^v+b=\{a u^v+b:u\in U\}.$$

In particular the subspace in this description is inside the field of values, and is not required to be a subfield. The conclusion concerns existence of a polynomial with exactly this image.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md) supplies $E$. [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../subfields-correspond-to-divisors.md) specifies the possible scalar fields $\mathbb F_{p^k}$.
- [Submodule](../../../../Algebra/modules/submodule.md), specialized to $E$ as a vector space over the chosen subfield, describes the additive and scalar closure of $U$.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md) apply with one input and one output over $E$. The bound in the definition follows by counting fibers: [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) applies to each $f(X)-c$ with $c\in V_f$.

## Proof depends on


- For necessity, Lemma 4.1 uses Mills’s linearized polynomial to express the image as a translate of powers of roots; rescaling the root space by a nonzero root puts $1$ in $U$, and comparing the $p^k$-powers of $y$ and $y+1$ shows that the normalized space lies in $E$ (p. 8).
- For sufficiency, Lemma 4.2 uses a linearized polynomial $M$ with $T_U(M(X))=X^q-X$, where $T_U(X)=\prod_{u\in U}(X-u)$, to realize $U$ minimally, then proves that $aM(X)^v+b$ realizes the required set without losing minimality (pp. 8–9).
- [A normalized power space descends to the field of its powers](normalized-power-space-descent.md)
- [The root polynomial of a subspace power image](powered-subspace-root-polynomial.md)
- [A linearized complement has nonzero constant derivative](linearized-complement-derivative.md)
- [Affine changes of output preserve exact images and minimality](affine-transport-value-minimality.md)
- [Evaluation of a polynomial power](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/evaluation-of-a-polynomial-power.md), for the exact image of $M^v$.

## Expansion

Establish both implications of Theorem 2.2 for $|S|>2$, with exact image $V_f=S$, positive polynomial degree, and $|V_f|=\lceil q/\deg f\rceil$ imposed on the same polynomial.

Necessity: supply the sparse translated value-polynomial conclusion of Mills’s theorem (Theorem 3.5(i), (iv)). Use it to obtain the linearized root space $U_0$ in an algebraic closure with $S=b+U_0^v$, then rescale by a nonzero root $u$ to obtain $U=u^{-1}U_0$ containing $1$ and the nonzero scalar $a=u^v\in E$. The descent lemma supplies $U\subseteq E$ once the normalized power image lies in $E$.

Sufficiency: supply the subspace-polynomial and compositional-divisibility results of Lemma 3.3(i), (iii) to obtain a linearized $M$ with $T_U(M(X))=X^q-X$. Establish that $M$ has exact image $U$ and attains the degree-based minimum, using the nonzero derivative and the differential criterion of Theorem 3.6. Use the powered root-polynomial formula and that criterion to show that $M^v$ has exact image $U^v$ and attains the minimum at degree $v\deg M$. The affine transport lemma then gives the same two properties for $aM^v+b$ with image $S$.

## Related results

- [Orbit decomposition for minimal value-set polynomials with subfield image](https://github.com/facebookresearch/atlas-lean/blob/ca1af3188aec7009a37f2a82a6dd72e5892828e7/graph/roadmap/Algebra/polynomials/polynomial-maps-between-affine-spaces/minimal-value-polynomials-with-subfield-image/orbit-decomposition.md) describes polynomials for a fixed subfield image; the criterion here asks which subsets are images in the first place.

## Sources

- Herivelto Borges and Lucas Reis, *Minimal value set polynomials*, *Advances in Mathematics* **482**, Part B (2025), article 110627. DOI `10.1016/j.aim.2025.110627`; Zbl 1590.11192. Locators for [arXiv:2508.07113v1](https://arxiv.org/abs/2508.07113v1): value-set minimum, p. 1; Definition 2.1 and Theorem 2.2, p. 3; Lemmas 4.1 and 4.2 and their proofs, pp. 8–9.
