# Integer-quotient lifts model degree-one circle maps equivariantly

Write $T=\mathbb R/\mathbb Z$ additively. The space $L$ of continuous lifts
$F:\mathbb R\to\mathbb R$ with $F(t+1)=F(t)+1$, with uniform convergence on
$[0,1]$, has quotient $L/\mathbb Z$ homeomorphic to the degree-one subspace
$M_1$ of the compact-open mapping space $\operatorname{Map}(T,T)$.
For the domain action $(a\cdot f)(t)=f(t+a)$, the averaged-lift deformation
is an equivariant strong deformation retraction onto the rotations. It restricts
to the orientation-preserving smooth diffeomorphisms with their smooth
compact-open topology. The singular action on $M_1$ models the degree-one
component of the derived simplicial mapping space with the same domain action,
and equivalences of these action diagrams induce equivalences of their Borel spaces.

## Proof sketch

In the topological model let $T=\mathbb R/\mathbb Z$. A path lift of $f$ on
$[0,1]$ is obtained by subdividing into intervals whose images lie in covering
arcs; its endpoint difference is the degree. For degree one it extends by
the lift equation to all of $\mathbb R$. Two lifts differ by a constant integer.
Fix a map $f$ and one lift $F$. If a map $g$ is uniformly close to $f$,
the pointwise quotient $g/f$ (in multiplicative circle notation) lies in a fixed
open arc about $1$, where the normalized logarithm is continuous. Add this real
logarithm to $F$. This gives a continuous local section in the uniform topology,
which agrees with the compact-open topology for the compact domain. It proves the
claimed quotient topology, not the existence of a global section.

Set $m(F)=\int_0^1(F(t)-t)\,dt$ and
$H_s(F)(t)=t+(1-s)(F(t)-t)+s\,m(F)$ for $0\leq s\leq1$. The mean is bounded
by the uniform norm of the periodic deviation. The formula preserves the lift
relation, commutes with integer translation, is jointly continuous, fixes the
rotations and ends at the rotation by $m(F)$ modulo $\mathbb Z$. For $F_a(t)=F(t+a)$,
periodicity gives $m(F_a)=a+m(F)$ and $H_s(F_a)(t)=H_s(F)(t+a)$. For a positive
smooth lift the derivative is $(1-s)F'(t)+s>0$; the same formula is continuous
for every smooth compact-open seminorm. The resulting retraction need not be a
group homomorphism.

For the comparison, let $K=B\mathbb Z$, $G=\operatorname{Sing}(T)$ and let
$j:K\to G$ be the group map taking the positive generator to the positive loop.
Applying the product-preserving singular functor to evaluation gives a comparison
$\operatorname{Sing}\operatorname{Map}(T,T)\to G^G$. In simplicial degree $q$
this uses the exponential law for $T$ and $|\Delta^q|$, followed by pullback along
the counit $|G|\to T$: the target identifies with the singular mapping space from
$|G|$ to $T$ by the realization–singular adjunction and the product formula for
realization. The counit is a weak equivalence of cofibrant spaces ($T$ is a CW
space), so this is a weak equivalence of derived mapping spaces. It commutes with
the $G$-action by evaluation. Now use $j^*:G^G\to G^K$ and $j_*:K^K\to G^K$;
both are weak equivalences since the domains are cofibrant and the targets Kan.
These maps are $K$-equivariant under precomposition, restricting the original
action along $j$ where appropriate. The positive generator identifies the
degree-one components. Delooping $j$ and taking the homotopy colimit give the
corresponding comparison on Borel spaces.

## Depends on

- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [The circle infinity-group and its delooping](circle-infinity-group-model.md)

## Proof depends on

- [The realization–singular adjunction](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-realization-adjunction.md)
- [The realization–singular counit is a weak homotopy equivalence](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-realization-counit-weak-equivalence.md)
- [The singular simplicial set is Kan](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-complex-is-kan.md)

## Expansion

Separate the topology of the lift quotient, the equivariance and smooth restriction
of the deformation, and the comparison of derived simplicial mapping spaces. Track
the positive generator and the domain action through the comparison.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Theorem 2.18 proof, pp. 41–42, for the rotation group, equivariant mapping-space equivalence and quotient; the lift formula above gives the proof in the compact-open model.
- Jacob Lurie, *Higher Topos Theory*, Princeton University Press (2009), [corrected edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §1.1.4, for realization, singular complexes and products.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Proposition IV.3.2(i), for the natural domain action on the free loop space; the comparison here is space-valued.
