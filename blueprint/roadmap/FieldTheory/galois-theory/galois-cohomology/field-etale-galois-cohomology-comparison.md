# Field etale cohomology is continuous Galois cohomology

Fix a field $F$ and a geometric point of $\operatorname{Spec} F$ with separably
closed field $\bar F$. Choose the separable closure $F^{\mathrm{sep}}$ inside
$\bar F$ and write $G_F=\operatorname{Gal}(F^{\mathrm{sep}}/F)$.
Taking the geometric stalk identifies abelian sheaves on the small étale site of
$\operatorname{Spec} F$ with discrete continuous $G_F$-modules and gives

$$
R\Gamma_{\acute{e}t}(F,\mathcal F)
\simeq R\Gamma_{G_F}(\mathcal F_{\bar F}).
$$

For a positive integer $m$ invertible in $F$, the stalk of the roots sheaf $\mu_m$
is the group $\mu_m(F^{\mathrm{sep}})$ with its natural Galois action. Thus the
comparison identifies the étale cohomology of the mod-$m$ Tate coefficients with
the continuous cohomology of their Tate-twisted discrete Galois modules.

## Proof sketch

Finite étale schemes over $F$ correspond by the geometric fibre functor to finite
continuous $G_F$-sets. This comparison with its covers gives the stalk equivalence
of the small étale topos with discrete continuous $G_F$-sets, and hence of their
abelian objects. Global sections correspond to invariants. The equivalence of
abelian categories is exact and preserves injective objects, so applying global
sections to an injective resolution corresponds to applying invariants to the
transported resolution. The description of the roots stalk respects the Galois
action and its tensor powers.

## Depends on

- [Derived Sections](../../../AlgebraicGeometry/not-yet-classified/small-etale-derived-cohomology/derived-sections.md)
- [Roots Sheaf](../../../AlgebraicGeometry/not-yet-classified/small-etale-torsion-coefficients/roots-sheaf.md)
- [Tate Twist](../../../AlgebraicGeometry/not-yet-classified/small-etale-torsion-coefficients/tate-twist.md)
- [Cohomology with discrete coefficients](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md)

## Proof depends on

- [Finite étale coverings of a connected scheme form a Galois category](../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/finite-etale-coverings-form-a-galois-category.md)

## Sources

- The Stacks Project, [finite étale schemes over a field](https://stacks.math.columbia.edu/tag/03QR), Lemma 58.2.2.
- The Stacks Project, [cohomology of a point](https://stacks.math.columbia.edu/tag/03QQ), Lemmas 59.59.1–59.59.2 and Example 59.59.3 (the roots of unity with their Galois action).
