# Actual adjunctions and walking-adjunction comparisons

In a strict 2-category, an adjunction specified by its adjoints, unit, counit and both triangle equations is classified by a unique strict 2-functor from the free walking adjunction. In a quasi-category-enriched category K, an adjunction in its homotopy 2-category K_2 lifts to a homotopy-coherent adjunction. The stronger extension theorem retains the chosen adjoints, unit, counit and one specified triangle simplex; it need not retain both arbitrary prescribed triangle simplices. Coherent adjunctions induce adjunctions in K_2 by restriction and passage to the homotopy 2-category. Model comparison uses the specified cosmological biequivalences of (∞,1)-category models.

## Depends on

- [Enriched categories and full functor mapping objects](../../../enriched-categories/development-route/enriched-functor-mapping.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)
- [Strict bicategory](../bicategorical-prerequisites/strict-bicategories.md)
- [Strict pseudofunctors: definition](../../strict-pseudofunctors/statement.md)
- [Simplicial set](../../../../Topology/simplicial-homotopy-theory/simplicial-set.md)
- [Nerve of a category](../../../../Topology/simplicial-homotopy-theory/nerve-of-category.md)
- [Kan complex](../../../../Topology/simplicial-homotopy-theory/kan-complex.md)
- [Quasicategory](../../../../Topology/simplicial-homotopy-theory/quasi-category.md)
- [The homotopy category functor is strong monoidal for products](../../../../Topology/simplicial-homotopy-theory/development-route/monoidal-homotopy-category-functor.md)
- [Simplicial categories and coherent nerve presentations](../../../../Topology/simplicial-homotopy-theory/development-route/simplicial-category-presentations.md)
- [Quasicategory cores, equivalences and lifting](../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md)
- [Segal and complete Segal-space presentations](../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [Marked simplicial sets](../../../../Topology/simplicial-homotopy-theory/marked-simplicial-sets/marked.md)

## Proof depends on

- [The image of an adjunction under a pseudofunctor](pseudofunctor-adjunctions.md)

## Expansion

1. The free strict walking adjunction: its two objects, adjoints, unit, counit and both triangle equations; the left and right adjunction orientations are separate choices.
2. The simplicial walking adjunction, its parental subcomputads and the finite presentation with two triangle simplices.
3. Restriction and existence of coherent extensions for adjunctions in the homotopy 2-category of a quasi-category-enriched category $K$. For objects $A,B$ of $K$ the hom-category is $h(K(A,B))$, where $h$ denotes the homotopy category functor.
4. Extension fixing the left adjoint $f$, right adjoint $u$, unit $\eta$, counit $\varepsilon$ and specified triangle simplex $\beta$ at $f$, with the triangle simplex at $u$ allowed to vary.
5. Relative extension along parental subcomputad inclusions, with a local isofibration of quasi-category-enriched categories and a compatible fixed-boundary lifting square.
6. Contractibility and the Kan property for the space of coherent extensions of a fixed counit.
7. Contractibility and the Kan property for the space of coherent extensions of a fixed left adjoint.
8. Preservation of a supplied finite adjunction presentation, including both triangle witnesses, by a simplicial functor.
9. The biequivalence of homotopy 2-categories and the bijection on natural-isomorphism classes of parallel functors for the cited cosmological biequivalences of $(\infty,1)$-category models.
10. Preservation and reflection of adjointness of a given pair and of existence of left or right adjoints under these comparisons, distinct from reverse fixed-boundary lifting.

## Source-specific criteria

### The strict 2-category walking adjunction

Write Adj_2 for the free 2-category containing a distinguished adjunction. For a strict 2-category K and specified data f:B→A, u:A→B, η:Id_B⇒uf and ε:fu⇒Id_A satisfying

(ε f) ∘ (f η) = Id_f,

(u ε) ∘ (η u) = Id_u,

Schanuel–Street’s Proposition on page 83 gives a unique strict 2-functor Adj_2→K carrying the distinguished adjunction to this data. The converse is restriction to the distinguished generators. Both triangle conditions here are equations of 2-cells.

### Coherent extension in a quasi-category-enriched category

Let K have quasi-categories as its mapping objects, and let K_2=h_*K be its homotopy 2-category. Use the simplicial walking adjunction Adj_Δ of Riehl–Verity and the finite presentation in Observation 4.3.2. In the paper’s convention f:B→A and u:A→B, the chosen triangle simplex β lies in K(B,A): its two composable edges are fη:f→fuf and εf:fuf→f, and its diagonal is the degenerate edge Id_f. The other triangle simplex α lies in K(A,B), with edges ηu:u→ufu and uε:ufu→u and degenerate diagonal Id_u.

Theorem 4.3.11 constructs a simplicial functor H:Adj_Δ→K with H(f)=f, H(u)=u, H(ε)=ε, H(η)=η and H(β)=β. Remark 4.3.12 states that H(α) may differ from the separately chosen α; simultaneous preservation of both chosen triangle simplices can fail. Definition 4.3.13 identifies a coherent adjunction as a lift through K→K_2 of the 2-functor classifying the adjunction. Thus restriction and coherent extension compare existence of adjunctions, while the fixed-data extension statement has the one-triangle boundary above.

### The relative fixed-boundary extension theorem

Use Theorem 4.3.8 with quasi-category-enriched categories K and L and a simplicial functor P:K→L that is a local isofibration, as specified in Notation 4.3.3. Let A⊆A′ be parental subcomputads of Adj_Δ, with A containing f, u and ε. Suppose K_2 has the chosen adjunction f⊣u, and a commutative lifting square is supplied by T:A→K and S:A′→L, with T(f)=f, T(u)=u and T(ε)=ε. Then there is a lift A′→K extending T and mapping to S under P. Additional fixed boundary data must belong to the specified parental subcomputad; the theorem does not replace that condition by an arbitrary finite triangle presentation.

### Homotopical uniqueness with its specified boundary

Theorem 4.4.11 states that the paper’s space E_ε of coherent adjunctions extending a fixed counit ε is a contractible Kan complex. Theorem 4.4.18 states the analogous result for the space E_f extending a fixed left adjoint f. These are the extension spaces defined in Section 4.4, with their stated boundary conditions.

### Eligible model comparisons and forward witness transport

For the ∞-cosmoi of quasi-categories, complete Segal spaces, Segal categories and naturally marked simplicial sets, use the cosmological biequivalences of Riehl–Verity’s 2020 Example 3.6.3. Definition 3.6.2 requires a cosmological functor, preserving the specified ∞-cosmos limits and isofibrations, that is surjective on objects up to equivalence and a local equivalence of mapping quasi-categories. Proposition 3.6.4 gives the induced biequivalence of homotopy 2-categories and the bijection on natural-isomorphism classes of parallel functors. Theorem 3.6.6 preserves and reflects adjointness of a given pair and existence of left or right adjoints. These are comparisons of models of (∞,1)-categories.

Observation 4.3.2 of the 2016 article separately shows that any supplied finite adjunction presentation maps forward under a simplicial functor to the image presentation, including both image triangle witnesses. The reverse coherent extension and the relative fixed-boundary lift retain the hypotheses stated above.

## References

- Stephen Schanuel and Ross Street, [*The free adjunction*](https://www.numdam.org/item/CTGDC_1986__27_1_81_0.pdf), *Cahiers de topologie et géométrie différentielle catégoriques* 27(1) (1986), 81–83, the explicit construction and the Proposition on page 83.
- Emily Riehl and Dominic Verity, [*Homotopy coherent adjunctions and the formal theory of monads*](https://doi.org/10.1016/j.aim.2015.09.011), *Advances in Mathematics* 286 (2016), 802–888, Proposition 3.3.4, Observations 4.3.1–4.3.2, Theorems 4.3.8 and 4.3.11, Remark 4.3.12, Definition 4.3.13 and Theorems 4.4.11 and 4.4.18. [Readable published PDF](https://emilyriehl.github.io/files/adjunctions.pdf).
- Emily Riehl and Dominic Verity, [*Infinity category theory from scratch*](https://higher-structures.math.cas.cz/api/files/issues/Vol4Iss1/RiehlVerity), *Higher Structures* 4(1) (2020), 115–167, Definition 3.6.2, Example 3.6.3, Proposition 3.6.4 and Theorem 3.6.6.
