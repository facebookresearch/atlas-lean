# Mittag-Leffler inverse systems are acyclic for the limit

Let $\mathrm{Ab}(\mathbb{N})$ be the abelian category of inverse systems $(A_n)_{n \ge 1}$ of abelian
groups, and $R^p\varprojlim$ the right derived functors of the left exact functor
$\varprojlim \colon \mathrm{Ab}(\mathbb{N}) \to \mathrm{Ab}$. If $(A_n)$ satisfies the
[Mittag-Leffler condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md),
in particular if every transition map is surjective, then $(A_n)$ is right acyclic for
$\varprojlim$: $R^p\varprojlim A_n = 0$ for every $p > 0$, and in particular
$R^1\varprojlim A_n = 0$.

This is the Stacks Project's Lemma 15.88.1, item (3).

## Expansion

This node is still to be broken down. The Stacks Project's proof of Lemma 15.88.1 says: "It follows
from Derived Categories, Lemma 13.15.6 using Homology, Lemma 12.31.3 that every ML system is right
acyclic for $\lim$, i.e., (3) holds." A good expansion states and links:

- Derived Categories, Lemma 13.15.6: for a set $\mathcal{I}$ of objects of an abelian category such
  that every object is a subobject of an element of $\mathcal{I}$, and such that for a short exact
  sequence $0 \to P \to Q \to R \to 0$ with $P, Q \in \mathcal{I}$ also $R \in \mathcal{I}$ and
  $0 \to F(P) \to F(Q) \to F(R) \to 0$ is exact, every object of $\mathcal{I}$ is acyclic for $RF$;
  with its proof;
- its first hypothesis for $\mathcal{I}$ the Mittag-Leffler systems, which is
  [Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system](inverse-systems-embed-in-mittag-leffler-systems.md);
- its second hypothesis, Homology, Lemma 12.31.3, items (2) and (3): in a short exact sequence of
  inverse systems $0 \to (A_i) \to (B_i) \to (C_i) \to 0$, if $(B_i)$ is Mittag-Leffler then so is
  $(C_i)$, and if $(A_i)$ is Mittag-Leffler then
  $0 \to \varprojlim_i A_i \to \varprojlim_i B_i \to \varprojlim_i C_i \to 0$ is exact. The Stacks
  Project's proof of that lemma is "Nice exercise. See Algebra, Lemma 10.87.1 for part (3)."

For towers indexed from $0$, the vanishing of the cokernel of the difference map
$\prod_n A_n \to \prod_n A_n$ for a Mittag-Leffler tower is
[Mittag-Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md),
and the surjectivity of that map is
[The difference map of a Mittag-Leffler tower is surjective](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/difference-map-surjective-of-is-mittag-l.md).

## Depends on

- [Is Mittag Leffler](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md),
  for the Mittag-Leffler condition

## Sources

- The Stacks Project, Tag 07KW (Lemma 15.88.1), item (3), and its proof,
  <https://stacks.math.columbia.edu/tag/07KW>.
- The Stacks Project, Tag 05T8 (Derived Categories, Lemma 13.15.6) and its proof,
  <https://stacks.math.columbia.edu/tag/05T8>, and Tag 02N1 (Homology, Lemma 12.31.3),
  <https://stacks.math.columbia.edu/tag/02N1>.
