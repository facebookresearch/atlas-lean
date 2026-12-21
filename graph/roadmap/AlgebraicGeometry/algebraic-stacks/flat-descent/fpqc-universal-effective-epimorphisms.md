# Universal effective epimorphisms for fpqc coverings

Every arbitrary fpqc covering family $\{T_i \to T\}_{i \in I}$ of schemes is a universal effective epimorphism in the category of schemes, and a family of affine morphisms is a universal effective epimorphism whenever it satisfies the module equalizer and universal submersiveness criteria.

Let $T$ be a scheme and let $\{f_i \colon T_i \to T\}_{i \in I}$ be an fpqc covering: each $f_i$ is flat, and for every affine open $U \subset T$ there exist finitely many indices $i_1, \dots, i_n \in I$ and affine opens $V_j \subset T_{i_j}$ such that $U = \bigcup_{j=1}^n f_{i_j}(V_j)$.

**Universal effective epimorphism for fpqc families.** For every morphism of schemes $T' \to T$, writing $T'_i = T_i \times_T T'$ and $T'_{ij} = T'_i \times_{T'} T'_j$, and for every scheme $Y$, the diagram of sets

$$\operatorname{Mor}_{\mathrm{Sch}}(T', Y) \longrightarrow \prod_{i \in I} \operatorname{Mor}_{\mathrm{Sch}}(T'_i, Y) \rightrightarrows \prod_{i, j \in I} \operatorname{Mor}_{\mathrm{Sch}}(T'_{ij}, Y)$$

is an equalizer diagram.

**Affine universal effective epimorphism criterion.** Let $\{f_i \colon \mathrm{Spec}(A_i) \to \mathrm{Spec}(A)\}_{i \in I}$ be a family of morphisms of affine schemes. If $\{f_i\}$ is a universal effective epimorphism in the category of schemes, then for every $A$-module $M$ the diagram

$$M \longrightarrow \prod_{i \in I} M \otimes_A A_i \rightrightarrows \prod_{i, j \in I} M \otimes_A A_i \otimes_A A_j$$

is an equalizer of $A$-modules. Conversely, if this equalizer condition holds for every $A$-module $M$ and for every affine base change $Y \to \operatorname{Spec}(A)$ the map $\coprod_{i \in I} X_i \times_X Y \to Y$ (for $X_i = \mathrm{Spec}(A_i)$, $X = \mathrm{Spec}(A)$) is submersive on underlying topological spaces, then $\{f_i\}$ is a universal effective epimorphism in the category of schemes.

## Depends on

- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Canonical Cover](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/canonical-and-subcanonical-topologies/canonical-cover.md)

## Proof depends on

- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Canonical Cover](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/canonical-and-subcanonical-topologies/canonical-cover.md)
- [Cech exact](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/the-initial-tensor-ech-sequence-for-a-faithfully/cech-exact.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 022B](https://stacks.math.columbia.edu/tag/022B)), Lemma ([Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)), Lemma ([Tag 0EUA](https://stacks.math.columbia.edu/tag/0EUA)), and Lemma ([Tag 0EUD](https://stacks.math.columbia.edu/tag/0EUD)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Theorem 2.55, pp. 42–44.
