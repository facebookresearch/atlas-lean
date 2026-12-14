# Quotient data over algebraic-space test objects

**Lemma.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. Regard $\mathrm{Quot}_{\mathcal F/X/B}$ as a sheaf for [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md) on $\mathrm{Sch}/S$. For any algebraic space $T$ over $S$,

$$
\operatorname{Mor}_{\operatorname{Sh}((\mathrm{Sch}/S)_{\mathrm{fppf}})}
(T,\mathrm{Quot}_{\mathcal F/X/B})
=
\left\{
(h, \mathcal F_T \twoheadrightarrow \mathcal Q)
\right\},
$$

where $h \colon T \to B$ is a morphism over $S$, $X_T = X \times_{B,h} T$, $\mathcal F_T$ is the pullback of $\mathcal F$, and $\mathcal F_T \twoheadrightarrow \mathcal Q$ is a quotient (identified by kernel) with $\mathcal Q$ a quasi-coherent $\mathcal O_{X_T}$-module of [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md), flat over $T$, with scheme-theoretic support proper over $T$.

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- The Stacks Project, Lemma Tag 0D3U, extension of quotient data to algebraic spaces.
- The Stacks Project, Descent on Spaces, Lemma Tag 0422, descent of properness.
- The Stacks Project, Morphisms of Spaces, Lemma Tag 089C, compatibility of scheme-theoretic support with flat base change.

## Expansion

State and prove Lemma Tag 0D3U. State and prove descent of properness in Lemma Tag 0422 and compatibility of scheme-theoretic support with flat base change in Lemma Tag 089C, including their application to a surjective étale cover of an algebraic-space test object.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), Situation [Tag 09TR](https://stacks.math.columbia.edu/tag/09TR), and Lemma [Tag 0D3V](https://stacks.math.columbia.edu/tag/0D3V), statement and proof.
