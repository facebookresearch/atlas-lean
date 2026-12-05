# The coherent ordinal S sequence

For a commutative ring R, let Seq_n=r_(K_n) on SmNC_R=(Cat_R^fp)^op, and let PSeq_n=r_(C_n). An ordinal map α:[m]→[n] acts on C projectives by t_i↦t_(α(i)). On K projectives k_i (1≤i≤m), with k_0=0, it acts by k_i↦cofib(k_(α(0))→k_(α(i))). These define the source simplicial presheaves Seq and PSeq. The maps U_n and I_n give a coherent sequence const(r_(Mod_R))→PSeq→Seq whose composite is zero.

## Construction

The flag equivalence transports every S face and degeneracy to the stated cofiber formula, including repeated vertices and α(0)>0. The cofiber-of-cofibers identity makes the inclusion I natural with these operators; the evaluation U is natural because it sends every ordinal projective and arrow to the unit and identity. Coherent composition follows from the gap-diagram restriction functor, rather than independent choices of cofibers.

## Depends on

- [Evaluation at the initial ordinal gives an exact localization](ordinal-evaluation-localization.md)
- [Gap diagrams are equivalent to finite flags](../../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/stable-gap-flag-equivalence.md)
- [S Construction](../../../../../Topology/not-yet-classified/stable-infinity-sconstruction/s-construction.md)
- [Sifted presheaf completion](../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/bar-and-sifted-colimits/sifted-presheaf-completion.md)

## Proof depends on

- [Cofibers form a functor on arrows](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/cofiber-composition/cofiber-functor.md)
- [Cofiber of successive quotient maps](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/cofiber-composition/cofiber-of-cofibers.md)

## Sources

- Marco Robalo, K-theory and the bridge from motives to noncommutative motives, Advances in Mathematics 269 (2015), 399–550, DOI 10.1016/j.aim.2014.10.011 — [source edition](https://doi.org/10.1016/j.aim.2014.10.011), Remark 4.44, pp. 538–539, the unique simplicial representable Seq inherited from Construction 4.14.
- Andrew Blumberg, David Gepner and Gonçalo Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [source edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), Definitions7.1 and7.5, pp789–791, ordinal restrictions and their cofiber-diagram coherence.
