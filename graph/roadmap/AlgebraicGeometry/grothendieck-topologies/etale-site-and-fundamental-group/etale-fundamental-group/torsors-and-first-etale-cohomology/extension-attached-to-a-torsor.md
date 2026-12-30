# The extension attached to a torsor

Let $\mathcal{C}$ be a category with morphisms in universe $v$ and objects in universe $u$, $J$ a
Grothendieck topology on it, $R$ a ring in universe $\max(u, v)$ and $M$ a sheaf of $R$-modules,
with $R$-modules in that universe, on $(\mathcal{C}, J)$. Let $P$ be an $M$-torsor. Over each
object $U$ let

$$E^{\mathrm{pre}}_P(U) = \bigl(M(U) \times R[P(U)]\bigr) / \langle (m, [p] - [p \cdot m]) \rangle,$$

the quotient of the product of $M(U)$ with the free $R$-module on $P(U)$ by the submodule spanned by
the elements $(m, [p] - [p \cdot m])$ for $p \in P(U)$ and $m \in M(U)$, so that $[p \cdot m]$ is
identified with $[p] + m$. These form a presheaf of $R$-modules, with the maps
$M \to E^{\mathrm{pre}}_P$, $m \mapsto (m, 0)$, and $E^{\mathrm{pre}}_P \to R$ to the constant
presheaf, $[p] \mapsto 1$.

1. The presheaf sequence $M \to E^{\mathrm{pre}}_P \to R$ is exact, and its first map is injective
   on the sections over every object.
2. Let $E_P$ be the sheafification of $E^{\mathrm{pre}}_P$. The sequence of sheaves of $R$-modules

    $$0 \to M \to E_P \to R \to 0,$$

    with $R$ the constant sheaf, obtained by sheafifying, is short exact.

The augmentation $E^{\mathrm{pre}}_P(U) \to R$ is surjective over every $U$ with $P(U)$ nonempty,
hence locally surjective as $P$ is locally nonempty; sheafification is exact and turns locally
surjective maps into epimorphisms. This is the construction in the proof of Stacks' Lemma 21.4.3,
the pushout of $0 \to \operatorname{Ker}(\sigma) \to \mathbb{Z}[P] \to \mathbb{Z} \to 0$ along
$[s] - [s'] \mapsto h$ with $h \cdot s' = s$, written with a right action and over $R$.

## Depends on

- [Sheaf Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/sheaf-torsor.md), for $M$-torsors

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 21.4.3 (Tag 03AJ), the first paragraph of its proof (the free abelian sheaf
  $\mathbf{Z}[\mathcal{F}]$, the augmentation $\sigma$, the map $a$ and the pushout extension
  $\mathcal{E}$). Section 21.4 treats abelian sheaves, the case $R = \mathbb{Z}$.
