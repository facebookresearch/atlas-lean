# Strong normalization of λP

In the Church-style presentation of λP without λ-abstractions in constructors, every typable term is strongly β-normalizing.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)

## Proof depends on

- [Translating λP into simple types](translating-lambda-p-into-simple-types.md)
- [Strong normalization of full beta reduction in the simply typed lambda calculus](../../simply-typed-lambda-calculus-semantics-typing-normalization/strong-normalization-of-full-beta-reduction-in-t/full-beta-strongly-normalizing.md)

## Related topics

- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md): its Remarks summarize strong normalization for every system of the λ-cube
- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Expansion

- The proof needs subject reduction for restricted Church-style λP to reapply clause 3 of [Translating λP into simple types](translating-lambda-p-into-simple-types.md): given $\Gamma \vdash M : \tau$ and $M \to_\beta N$, establish $\Gamma \vdash N : \tau$, including for steps inside type annotations.
- The simulation must use one fixed target context throughout: an extension of the erased context in which clause 2 types the initial translation.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Definitions 10.3.1 and 10.3.2, Lemma 10.3.3, Corollary 10.3.4 (strong normalization), for the presentation of Remark 10.1.2 (not read; unverified).
- R. Harper, F. Honsell and G. Plotkin, [*A framework for defining logics*](https://homepages.inf.ed.ac.uk/gdp/publications/Framework_Def_Log.pdf), *Journal of the ACM* 40(1), 1993, Appendix A, Table 7 (p. 29), Theorem A.7, Definition A.9 and Lemmas A.12 and A.13 with the argument following A.13 (pp. 31–33 of Plotkin's copy): the use of strong normalization at simple types in the proof for LF, which also allows abstractions in type families.
