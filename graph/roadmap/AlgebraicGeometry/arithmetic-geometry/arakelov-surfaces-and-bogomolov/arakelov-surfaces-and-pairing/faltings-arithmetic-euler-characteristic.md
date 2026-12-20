# The Faltings arithmetic Euler characteristic

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let
$\pi \colon \mathcal X \to \operatorname{Spec}\mathcal O_K$ be a regular arithmetic surface
whose generic fibre has genus $g \ge 1$. Let $\overline{\mathcal L}$ be an Arakelov admissible
Hermitian line bundle on $\mathcal X$. The goal is to equip its determinant of cohomology
$\lambda(\mathcal L) = \det R\pi_*\mathcal L$ on $\operatorname{Spec}\mathcal O_K$ with the
Faltings metrics on the complex fibres. The definition to make precise is

$$
\chi_{\mathrm{Falt}}(\overline{\mathcal L}) :=
\widehat{\deg}\bigl(\lambda(\mathcal L),\|\cdot\|_{\mathrm{Falt}}\bigr) \in \mathbb R.
$$

## Expansion

Construct the determinant from a bounded finite projective representative of $R\pi_*\mathcal L$
and account for independence of that choice. For each embedding
$\sigma \colon K \hookrightarrow \mathbb C$, identify the complex fibre with the determinant
of cohomology on the corresponding Riemann surface. Specify how the Faltings metrics on these
lines respect conjugation.
Check the Hodge normalization on differentials and the degree convention against the cited
source: the target uses the [arithmetic degree](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
with all embeddings counted and no division by $[K:\mathbb Q]$.

## Depends on

- [Regular arithmetic surface](regular-arithmetic-surface.md)
- [Admissible Hermitian line bundles](admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Alternating determinant of a bounded complex](../../../schemes-and-morphisms/determinants-and-deligne-pairings/bounded-projective-determinants/determinant-object.md), for the determinant of a representative
- [The Faltings metric on the determinant of cohomology](faltings-determinant-metric.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md), for the degree on $\operatorname{Spec}\mathcal O_K$

## Proof depends on

- [Derived pushforward and base change for determinants of curve cohomology](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/native-cohomology-base-change.md), for the base-change map

The expansion must also justify the fibre identifications and independence of the representative.

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2,
  387–424, <https://doi.org/10.2307/2007043>, Theorems 1 and 3 (not read; unverified).
