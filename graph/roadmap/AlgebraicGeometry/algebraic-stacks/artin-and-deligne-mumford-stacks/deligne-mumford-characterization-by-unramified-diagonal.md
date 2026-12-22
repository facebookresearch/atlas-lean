# Characterization of Deligne–Mumford stacks by unramified diagonal

An algebraic stack $\mathcal{X}$ admits a surjective étale atlas from a scheme (that is, $\mathcal{X}$ is a Deligne–Mumford stack) if and only if its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is unramified.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$. Because $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces, $\mathcal{X}$ is called **DM** (`Tag 04YW`) if $\Delta_{\mathcal{X}}$ is unramified (meaning its base change to every scheme is an unramified morphism of algebraic spaces).

**Theorem (Deligne–Mumford diagonal criterion).** The following conditions on an algebraic stack $\mathcal{X}$ over $S$ are equivalent:

1. $\mathcal{X}$ is DM, i.e., its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is unramified;
2. $\mathcal{X}$ is a Deligne–Mumford stack; and
3. there exists a scheme $W$ over $S$ and a surjective étale $1$-morphism $W \to \mathcal{X}$.

In particular, since unramified morphisms are stable under base change, any algebraic stack admitting a scheme point $x \colon T \to \mathcal{X}$ whose automorphism algebraic space $\underline{\mathrm{Aut}}_{\mathcal{X}}(x) \to T$ is ramified (such as $B\mu_p$ over a field of characteristic $p > 0$) cannot have unramified diagonal and therefore is not Deligne–Mumford.

## Depends on

- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Is Deligne Mumford Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-deligne-mumford-stack.md)
- [Etale Atlas](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/etale-atlas.md)
- [Is Artin Stack of is Deligne Mumford Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack-of-is-deligne-mumford-sta.md)

## Proof depends on

- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Smooth groupoid presentation of an algebraic stack](smooth-groupoid-presentation-of-an-algebraic-stack.md)
- [Étale morphisms are the flat morphisms with étale fibres](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-iff-flat-and-etale-fiber-to-spec-r.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Theorem ([Tag 06N3](https://stacks.math.columbia.edu/tag/06N3)), Definition ([Tag 04YW](https://stacks.math.columbia.edu/tag/04YW)), and Definition ([Tag 03YO](https://stacks.math.columbia.edu/tag/03YO)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Theorem 8.1, pp. 70–72.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Theorem 8.3.3.
