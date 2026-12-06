# Formal subgroup categories and their representing rings

Quotient $\operatorname{Def}_R$ by its thin groupoid of degree-zero marked isomorphisms to obtain $\operatorname{Sub}_R$. Its object set is represented by the Lubin–Tate ring $L=E_0$. The degree-$r$ arrows with fixed source $[G]$ correspond to finite locally free closed subgroup schemes $K\subseteq G$ of rank $p^r$, with target $[G/K]$. The ring $L[r]$, finite free over $L$ via the source map, represents all degree-$r$ arrows. The source, target, identity and composition maps form a formal graded category scheme.

## Proof sketch

Rezk's Lubin–Tate theorem on complete local test rings gives the unique classifying map and unique marked isomorphism. Transport by these unique isomorphisms defines the quotient category. A homomorphism reducing to the relative Frobenius is finite locally free by adic division, of rank equal to the degree $p^r$ of its reduction, so its kernel has that rank. Conversely the quotient by such a subgroup reduces to relative Frobenius; transport the target marking through the induced identification with the Frobenius twist. The quotient property makes this the inverse construction. Apply finite-subgroup representability to the universal source. Its source and target maps induce respectively identity and $p^r$-power Frobenius on $k$; perfectness of $k$ makes their balanced composition tensor complete local with residue field $k$. Yoneda gives the category maps and their identities from composition of quotient isogenies.

## Depends on

- [The category of deformations of Frobenius](deformation-of-frobenius-category.md)

## Proof depends on

- [Change of base for marked formal group deformations](marked-formal-group-deformation.md)
- [Lubin–Tate representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [Finite subgroups of the universal formal group](strickland-finite-subgroup-representability.md)
- [Quotient of a formal group by a finite subgroup](finite-subgroup-formal-group-quotient.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §§11.4–11.6, Propositions 11.3–11.5 and Corollary 11.6 (pp. 370–371); arXiv:0902.2499v2, §§11.6–11.12.
