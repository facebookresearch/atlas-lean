# Frey's characterization of realizability toposes

Combining the characterization of partitioned assemblies with the description of realizability toposes as exact completions, Frey characterized the categories equivalent to a realizability topos.

**Terminology.** A category is *exact* when it has finite limits, every arrow factors as a regular epimorphism followed by a monomorphism, these factorizations are preserved by pullback, and each equivalence relation arises as the kernel pair of some arrow. An object $P$ is *projective* when every arrow $f : P \to X$ lifts along each regular epimorphism $e : Y \to X$, that is, $f = e g$ for some $g : P \to Y$. A category *has enough projectives* if every object is the codomain of a regular epimorphism from a projective. $\Gamma = \mathcal X(1, -)$ is the global-sections functor. When $\Gamma$ has a right adjoint, closed arrows and discrete or separated objects are understood as for [local categories](local-categories.md).

**Theorem (Frey).** A locally small category $\mathcal X$ is equivalent to a realizability topos $\mathbf{RT}(A)$ over a PCA $A$ (in Frey's sense) if and only if

1. $\mathcal X$ is exact and locally cartesian closed;
2. $\mathcal X$ has enough projectives, and the projective objects are closed under finite limits in $\mathcal X$;
3. $\Gamma : \mathcal X \to \mathbf{Set}$ has a right adjoint that factors through the full subcategory of projectives;
4. there is a discrete and separated projective object $G$ admitting a closed map from every other projective object.

**About the proof.** By a result of Robinson and Rosolini, generalized to all PCAs, $\mathbf{RT}(A)$ is equivalent to the exact completion of $\mathbf{PAsm}(A)$; this step uses the axiom of choice, as does the lemma on discrete projective objects used below. Exact completions are the exact categories with enough projectives closed under finite limits, and their projectives recover the original category. Frey's characterization of $\mathbf{PAsm}(A)$ then gives a version of the theorem phrased through the full subcategory of projectives. Lemmas on exact completions of local categories, together with a theorem of Carboni and Rosolini (an exact completion is locally cartesian closed exactly when its projectives form a w.l.c.c. category), turn those conditions into conditions 1–4 on $\mathcal X$ itself.

## Depends on

- [Local categories](local-categories.md)
- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Proof depends on

- [Categories of partitioned assemblies are the w.l.c.c. well-pointed local categories with a discrete generic object](partitioned-assemblies-characterized-as-local-categories.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Expansion

- Missing subresult: RT(A) ≃ PAsm(A)_ex, the exact completion of partitioned assemblies (Frey Theorem 4.2, stated without proof; Robinson–Rosolini 1990, 2.2 and 4.2, for K1; Hofstra–van Oosten 2003, §2.3, in general). The source notes that this uses the axiom of choice.
- Missing subresult: characterization of exact completions (Frey Theorem 4.1, attributed to Robinson–Rosolini 1990, Proposition 4.1).
- Missing subresult: Carboni–Rosolini 2000, an exact completion is locally cartesian closed iff its category of projectives is w.l.c.c.
- Comparison with the [standard realizability topos](standard-realizability-topos.md), to be stated as its own result. For a PCA in the classical sense, Longley defines $\mathbf{RT}(A)$ as the exact completion of the regular category $\mathbf{Ass}(A)$ and states that it is equivalent to the tripos-theoretic construction of Hyland, Johnstone and Pitts and to the description of Robinson and Rosolini; with the axiom of choice its projectives are the partitioned assemblies, matching Frey's equivalence $\mathbf{RT}(A) \simeq \mathbf{PAsm}(A)_{\mathrm{ex}}$ (an ex/lex completion, where Longley's is an ex/reg completion). For a PCA in Frey's sense, the comparison passes through the Faber–van Oosten theorem that it is isomorphic, in the category of PCAs and applicative morphisms, to a classical PCA; the resulting identification is an equivalence of categories, not an equality.

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Section 4, the definition of exact categories and projectives, Theorems 4.1 and 4.2 with the remarks after them (pp. 12–13), Proposition 4.3, Lemmas 4.4–4.5 and Theorem 4.6 (pp. 13–14). Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public copies in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402): the [scanned PDF](https://era.ed.ac.uk/bitstreams/d89d1ffc-3313-4c63-b011-e8e7379f7b9f/download) and the [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download), whose page numbers agree; the report is also listed at the [LFCS report page](https://www.lfcs.inf.ed.ac.uk/reports/95/ECS-LFCS-95-332/). Page numbers are those printed in the thesis: the opening of Section 1.3 (p. 45; equivalent constructions of $\mathbf{RT}(A)$ and its definition as the exact completion of $\mathbf{Ass}(A)$) and Propositions 2.4.9–2.4.10 (pp. 84–86; projectives and the axiom of choice).
- E. Faber and J. van Oosten, *Effective operations of type 2 in PCAs*, Computability 5(2) (2016) 127–146, [doi:10.3233/COM-150048](https://doi.org/10.3233/COM-150048); read in [arXiv:1408.4984v1](https://arxiv.org/abs/1408.4984v1) (21 August 2014), whose numbering and pages are cited here: Definition 2.6 and the paragraph after it (p. 5) and Theorem 5.8 (p. 19).
