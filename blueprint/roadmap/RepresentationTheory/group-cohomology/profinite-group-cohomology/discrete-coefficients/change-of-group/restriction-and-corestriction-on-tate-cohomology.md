# Restriction and corestriction on Tate cohomology

Let $k$ be a commutative ring, $G$ a finite group and $H$ a subgroup. For a $k$-linear representation $A$ of $G$,
write $\operatorname{Res}_H A$ for its restriction to $H$, and let
$\iota_A \colon A \to \operatorname{Coind}_H^G(\operatorname{Res}_H A)$ and
$\nu_A \colon \operatorname{Coind}_H^G(\operatorname{Res}_H A) \to A$ be the unit and the counit of
[Restriction through Shapiro's lemma](restriction-through-shapiro-s-lemma.md) and
[Corestriction for subgroups of finite index](corestriction-for-subgroups-of-finite-index.md). Then
[Shapiro's lemma for Tate cohomology](shapiro-s-lemma-for-tate-cohomology.md) holds for $H \le G$, and, with the
isomorphisms $\mathrm{sh}$ it provides, there are for every $n \in \mathbb{Z}$ natural transformations
$\operatorname{res}^G_H$ from $A \mapsto \hat H^n(G, A)$ to $A \mapsto \hat H^n(H, \operatorname{Res}_H A)$ and
$\operatorname{cor}^H_G$ back, with values in $k$-modules, whose components at every $A$ are the composites

$$
\operatorname{res}^G_H = \mathrm{sh} \circ \hat H^n(\iota_A) \colon \hat H^n(G, A) \to \hat H^n(H, \operatorname{Res}_H A),
\qquad
\operatorname{cor}^H_G = \hat H^n(\nu_A) \circ \mathrm{sh}^{-1} \colon \hat H^n(H, \operatorname{Res}_H A) \to
\hat H^n(G, A),
$$

where $\hat H^n$ is [Tate cohomology](../../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md) and
$\hat H^n(f)$ is the map Mathlib's `tateCohomology` gives a morphism $f$ of representations of $G$. Their components
are $k$-linear, and they are natural in $A$.

## Expansion

Statement prerequisites:

- [Shapiro's lemma for Tate cohomology](shapiro-s-lemma-for-tate-cohomology.md), for $\mathrm{sh}$
- [Tate cohomology groups of a finite group](../../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md),
  for $\hat H^n$ and its functoriality

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, §3, p. 79 (the restriction and corestriction maps of (1.27) and (1.29) extend to all the Tate cohomology
  groups), with Example 1.27(b), p. 69, for restriction through Shapiro's lemma and Example 1.29, p. 70, for the
  construction of corestriction through Shapiro's lemma.
- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §6, the maps $i$ and $\nu$ before
  Proposition (1.6.5) and Proposition (1.6.5), pp. 63–64, and the Remark after Proposition (1.6.4), p. 63.
