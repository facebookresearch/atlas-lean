# Associated category in setoids of the Quot functor

**Definition.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. View $\mathrm{Quot}_{\mathcal F/X/B}$ as an fppf sheaf of sets on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ for [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md).

Define $\mathit{Quot}_{\mathcal F/X/B} = \mathcal S_{\mathrm{Quot}_{\mathcal F/X/B}}$ to be the split category fibred in sets (and hence a [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md) whose fibre categories have only identity morphisms) over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ associated to the sheaf $\mathrm{Quot}_{\mathcal F/X/B}$ by the split-category construction: its objects over an $S$-scheme $T$ are pairs $(T,\xi)$ with $\xi \in \mathrm{Quot}_{\mathcal F/X/B}(T)$, and a morphism $(T',\xi') \to (T,\xi)$ is an $S$-morphism $a \colon T' \to T$ satisfying $a^*\xi = \xi'$.

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md)

## Proof depends on

None; this is a definition.

## Expansion

State the general construction of the split category fibred in sets $\mathcal S_F$ associated to a presheaf or sheaf of sets $F$ from Algebraic Stacks, Section Tag 04SU (and Categories, Definition Tag 02Y1 and Example Tag 02Y2), and verify that when $F$ is an fppf sheaf, $\mathcal S_F$ is a stack in groupoids on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), proof of Proposition [Tag 09TU](https://stacks.math.columbia.edu/tag/09TU); Algebraic Stacks, Section [Tag 04SU](https://stacks.math.columbia.edu/tag/04SU) (*Split categories fibred in groupoids*).
