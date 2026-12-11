# Dependencies and the chase

- [Chasing tableau queries with functional and join dependencies](chasing-tableau-queries-with-functional-and-join-dependencie.md)
- [Satisfaction of an inclusion dependency](inclusion-dependencies-and-finite-implication.md)
- [Finite DB](finite-db.md)
- [Tuple- and equality-generating dependencies and the chase](tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Weakly acyclic dependencies have polynomially bounded chase](weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [Finite implication of functional and inclusion dependencies need not be unrestricted](finite-and-unrestricted-implication-of-functional-and-inclusion.md)
- [Successful terminating chases yield universal models](successful-terminating-chases-yield-universal-models.md)
- [Data exchange: universal solutions and certain answers of UCQs](data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Multivalued and join dependencies](multivalued-and-join-dependencies/README.md)

## Instances and projection inclusion

- [Relational schema](relational-schema.md)
- [Database instance](instance.md)
- [Finite database instance](is-finite.md)
- [Finite instances and their tagged rows](is-finite-iff-finite-tagged-rows.md)
- [Row images preserve finite instances](image.md)
- [Active domain of a database instance](active-domain.md)
- [Finite extents and finite active domain](is-finite-iff-finite-active-domain.md)
- [Ordered projection of a relation](ordered-projection.md)
- [Syntax of an inclusion dependency](ind.md)
- [A joint witness for a projected row](holds-in-iff-exists-row.md)
- [Reflexivity of projection inclusion](holds-in-refl.md)
- [Transitivity of projection inclusion](holds-in-trans.md)

## Implication of schema dependencies

A set of hypotheses may contain both functional and inclusion dependencies. Implication asks whether every whole instance satisfying all hypotheses also satisfies the conclusion. Unrestricted and finite implication use the same value domain ([*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Definition 9.2.1, p. 198). Taking the natural numbers as values recovers the book's countably infinite domain (§3.1). Finite implication restricts the relation extents, not the value domain. With finitely many relation names and finitely many attributes per relation, the extents are finite exactly when the active domain, the set of values occurring in the rows, is finite.

- [Functional and inclusion dependencies on a schema](dependency.md)
- [Satisfaction of a schema dependency](holds-in-2.md)
- [Unrestricted implication of dependencies](implies.md)
- [Finite implication of dependencies](finitely-implies.md)
- [Unrestricted implication gives finite implication](finitely-implies-of-implies.md)
- [Schema of the separating example](schema.md)
- [The column sequence $(A)$](col-a.md)
- [The column sequence $(B)$](col-b.md)
- [The functional dependency $A \to B$ on $R$](fd-ab.md)
- [The functional dependency $B \to A$ on $R$](fd-ba.md)
- [The inclusion dependency $R(A) \subseteq R(B)$](ind-ab.md)
- [The inclusion dependency $R(B) \subseteq R(A)$](ind-ba.md)
- [Hypotheses of the separating example](deps.md)
- [The instance of Figure 9.1(a)](descending.md)
- [The instance of Figure 9.1(b)](descending-with-loop.md)
- [Figure 9.1(a) satisfies the hypotheses](descending-holds-in-deps.md)
- [Figure 9.1(a) violates $R(B) \subseteq R(A)$](not-holds-in-ind-ba-descending.md)
- [Figure 9.1(b) satisfies the hypotheses](descending-with-loop-holds-in-deps.md)
- [Figure 9.1(b) violates $B \to A$](not-holds-in-fd-ba-descending-with-loop.md)
- [Finite implication of an inclusion dependency](finitely-implies-ind-ba.md)
- [No unrestricted implication of the inclusion dependency](not-implies-ind-ba.md)
- [Finite implication of a functional dependency](finitely-implies-fd-ba.md)
- [No unrestricted implication of the functional dependency](not-implies-fd-ba.md)
- [Proof ingredients for finite and unrestricted implication](implication-proofs/README.md)

## Projection and permutation of inclusion dependencies

- [Reindex](reindex.md)

## Tableau queries and the chase for functional and join dependencies

- [Tableau query](tableau-query.md)
- [Distinguished variables](is-distinguished.md)
- [Image of a free tuple under a valuation](valuate.md)
- [Answers of a tableau query](answers.md)
- [A tableau satisfies dependencies](satisfies.md)
- [Identifying two variables](subst.md)
- [Applying a substitution to a tableau query](map.md)
- [Adding a row](add-row.md)
- [One chase step](chase-step.md)
- [Terminal tableau query](is-terminal.md)

## The chase test for join dependencies and lossless joins

- [Tableau query of a join dependency](jd-tableau.md)
- [Lossless decomposition into finitely many schemes](lossless-decomposition.md)
- [The chase test is sufficient for implication](implies-jd-of-summary-mem.md)
- [Implication of a join dependency by the chase](implies-jd-iff-summary-mem.md)
- [Lossless decompositions are implied join dependencies](lossless-decomposition-iff-implies-jd.md)
- [Binary losslessness agrees with `LosslessJoin`](lossless-decomposition-pair-iff.md)
- [The lossless-join tableau test](lossless-decomposition-iff-summary-mem.md)

## The tableau chase is Church-Rosser

- [Extensionality for tableau queries](ext.md)
- [The chase is locally confluent](chase-step-locally-confluent.md)
- [The chase is confluent](chase-step-confluent.md)
- [The chase is Church-Rosser](terminal-unique.md)
- [The chase of a tableau query](chase.md)
- [The chase is reached by chasing](refl-trans-gen-chase.md)
- [The chase is terminal](is-terminal-chase.md)
- [Every terminal result is the chase](chase-eq-of-is-terminal.md)
- [The chase preserves answers on satisfying relations](answers-chase.md)

## Finite completeness of the inclusion dependency rules

- [Derives](derives.md)
