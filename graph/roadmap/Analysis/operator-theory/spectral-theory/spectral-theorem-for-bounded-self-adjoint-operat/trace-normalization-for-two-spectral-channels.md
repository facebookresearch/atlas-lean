# Trace normalization after a measurable change of spectral coordinates

Let $\mu_1,\mu_2$ be positive $\sigma$-finite Borel measures on $\mathbb R$, let $\nu=\mu_1+\mu_2$, and set $r_j=d\mu_j/d\nu$. Let $C(\lambda)$ be a measurable complex $2\times2$ matrix, invertible $\nu$-almost everywhere; neither $C$ nor its inverse need be uniformly bounded. Put

$$
W=C^*\operatorname{diag}(r_1,r_2)C,\qquad h=\operatorname{tr} W.
$$

To keep the same quadratic integrals while giving the matrix density trace one, the scalar measure is multiplied by $h$:

$$
d\mu=h\,d\nu,\qquad R=W/h,\qquad R\,d\mu=W\,d\nu.
$$

Here $r_1,r_2$ are taken finite-valued and $R=\tfrac12 I$ where $h=0$. Then $0<h<\infty$ holds $\nu$-almost everywhere, $\mu$ is $\sigma$-finite and $\mu$-almost everywhere $R$ is positive (Hermitian with nonnegative quadratic form) with trace one; $R\,d\mu=W\,d\nu$ means $\int_E v^*Rv\,d\mu=\int_E v^*Wv\,d\nu$ for every Borel set $E$ and every $v\in\mathbb C^2$. This factorization is unique: if $\mu'$ is a positive $\sigma$-finite Borel measure and $R'$ a measurable $2\times2$ matrix function, positive with trace one $\mu'$-almost everywhere, with $R'\,d\mu'=W\,d\nu$ in this sense, then $\mu'=\mu$ and $R'=R$ $\mu$-almost everywhere. The map $F\mapsto CF$ is unitary from the space of measurable $F\colon\mathbb R\to\mathbb C^2$ with $\int F^*RF\,d\mu<\infty$, taken modulo zero seminorm and with squared norm $\int F^*RF\,d\mu$, onto $L^2(\mu_1)\oplus L^2(\mu_2)$ (complex scalars, squared norm $\|g_1\|^2+\|g_2\|^2$), sending $F$ to the classes of the two components of $CF$. It intertwines every bounded scalar Borel multiplier: for bounded Borel $\varphi\colon\mathbb R\to\mathbb C$ it carries multiplication by $\varphi$ to multiplication of both components by $\varphi$. At $\nu$-almost every point $R$ has rank two where $r_1,r_2>0$ and rank one where just one of $r_1,r_2$ is positive.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)

## Expansion

A good expansion links:

- a page defining the space $L^2$ of $\mathbb C^2$-valued functions for a positive matrix density $R$ with respect to a scalar measure $\mu$;
- a page for the a.e. uniqueness of densities with respect to a $\sigma$-finite measure;
- a page showing that a Hermitian $2\times2$ matrix is determined by its quadratic form at $e_1$, $e_2$, $e_1+e_2$ and $e_1+ie_2$;
- a page showing that $C^*DC$ has the rank of $D$ when $C$ is invertible;
- the [Radon–Nikodym theorem](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/README.md), for the densities $r_1,r_2$ and $r_1+r_2=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=257), AMS Graduate Studies in Mathematics 157 (2014), §9.6, proof of Lemma 9.28, printed pp. 245–246, after (9.101), for the setting: the change-of-coordinates step of that proof, which forms $C^*\operatorname{diag}(r_1,r_2)C$ from a nonsingular matrix $C$. The main result is derived here.
