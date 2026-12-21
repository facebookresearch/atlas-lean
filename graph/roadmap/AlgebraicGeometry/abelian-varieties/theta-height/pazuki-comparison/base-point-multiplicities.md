# Base-point multiplicities of a hermitian linear system

Let $K$ be a number field, $S = \operatorname{Spec} \mathcal{O}_K$, $\pi \colon \mathcal{X} \to S$ a
flat quasi-projective integral scheme whose generic fibre $\mathcal{X}_K$ is smooth, and
$\overline{\mathcal{L}}$ a [hermitian line bundle](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
on $\mathcal{X}$. For a section $P$ of $\pi$ put

$$h_{\overline{\mathcal{L}}}(P) = \frac{1}{[K : \mathbb{Q}]} \widehat{\deg} \bigl( P^*
\overline{\mathcal{L}} \bigr),$$

with $\widehat{\deg}$ the [arithmetic degree](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
on $S$. Let $\overline{\mathcal{F}}$ be a hermitian vector bundle on $S$ with $\mathcal{F} \subset
\pi_* \mathcal{L}$ such that $\mathcal{L}_K$ is generated over $\mathcal{X}_K$ by its global sections
in $\mathcal{F}_K \subset H^0(\mathcal{X}_K, \mathcal{L}_K)$.

- The **base-point subscheme** $\mathcal{B}_{\mathcal{F}}$ of the linear system $\mathcal{F}$ is the
  closed subscheme of $\mathcal{X}$ whose ideal sheaf $\mathcal{I}_{\mathcal{B}_{\mathcal{F}}}$
  satisfies: the image of the canonical map $\pi^* \mathcal{F} \to \mathcal{L}$ is
  $\mathcal{I}_{\mathcal{B}_{\mathcal{F}}} \cdot \mathcal{L}$. It does not meet $\mathcal{X}_K$.
- For a section $P$ of $\pi$, $P^* \mathcal{B}_{\mathcal{F}}$ is an effective divisor on $S$, written

    $$P^* \mathcal{B}_{\mathcal{F}} = \sum_{\mathfrak{p}} \beta_{\mathfrak{p}}(\mathcal{L},
    \mathcal{F}, P) \, \mathfrak{p},$$

    the sum over the nonzero prime ideals of $\mathcal{O}_K$; the $\beta_{\mathfrak{p}}(\mathcal{L},
    \mathcal{F}, P)$ are nonnegative integers, almost all zero.
- For an embedding $\sigma \colon K \to \mathbb{C}$,

    $$\beta_\sigma(\overline{\mathcal{L}}, \overline{\mathcal{F}}, P) = -\frac{1}{2} \log \Bigl(
    \sum_{i=1}^{n} \lVert u_i \rVert_{\overline{\mathcal{L}}_\sigma}^2 (P_\sigma) \Bigr),$$

    where $(u_i)_{1 \le i \le n}$ is any orthonormal basis of $\overline{\mathcal{F}}_\sigma$, a
    subspace of $H^0(\mathcal{X}_\sigma, \mathcal{L}_\sigma)$.
- Let $\mathbb{P}(\mathcal{F}) = \operatorname{Proj} \operatorname{Sym} \mathcal{F}$, which Pazuki
  writes $\mathbb{P}(\check{\mathcal{F}})$, with its canonical quotient line bundle
  $\mathcal{O}(1)$, a quotient of the pull-back of $\mathcal{F}$, given the quotient metrics
  defined by $\overline{\mathcal{F}}$. The height $h_{\overline{\mathcal{F}}}$ of a point $Q$ of
  $\mathbb{P}(\mathcal{F}_K)$ is $[K : \mathbb{Q}]^{-1} \widehat{\deg}(Q^* \overline{\mathcal{O}(1)})$
  for the section of $\mathbb{P}(\mathcal{F})$ extending $Q$, and $i_K \colon \mathcal{X}_K \to
  \mathbb{P}(\mathcal{F}_K)$ is the morphism defined by the sections in $\mathcal{F}_K$.

For $\overline{\mathcal{F}} = \mathcal{O}_K^{N+1}$ with its standard metrics,
$h_{\overline{\mathcal{F}}}$ is the
[ℓ²-height](../../../../NumberTheory/heights-mahler-measure/l2-height-of-projective-points.md) on
$\mathbb{P}^N(K)$.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md),
  for hermitian line and vector bundles
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for $\widehat{\deg}$
- [ℓ²-height of a point of projective space](../../../../NumberTheory/heights-mahler-measure/l2-height-of-projective-points.md),
  for the comparison of $h_{\overline{\mathcal{F}}}$ with $h_2$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §4.1, pp. 34–35 (the height $h_{\overline{\mathcal{L}}}$, the
  subscheme $\mathcal{B}_{\mathcal{F}}$, equations (5) and (6), the height $h_{\overline{\mathcal{F}}}$
  and the map $i_K$); §2.1, p. 25 (the convention $\mathbb{P}(E) = \operatorname{Proj}
  \operatorname{Sym}(\check E)$); the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
