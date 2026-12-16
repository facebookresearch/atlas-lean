# The standard realizability topos over a partial combinatory algebra

The realizability topos over a partial combinatory algebra is obtained from its assemblies by formally adding quotients of all equivalence relations. Over Kleene's first algebra it is Hyland's effective topos.

**Exact categories.** In a category with pullbacks, an *equivalence relation* on $X$ is a relation $\rho : R \rightarrowtail X \times X$ that is reflexive, symmetric and transitive in the relational calculus. A regular category is *exact* if every equivalence relation is the kernel pair of some morphism. Relations in a regular category compose; below $\circ$ is relational composition, applied right to left, $\phi^\circ$ is the opposite relation, and $\le$ is inclusion of subobjects.

**Exact completion of a regular category.** For a regular category $\mathcal C$, the category $\mathrm{EC}(\mathcal C)$ has

- as objects, pairs $(X, \rho)$ with $\rho$ an equivalence relation on an object $X$ of $\mathcal C$;
- as morphisms $(X, \rho) \to (Y, \sigma)$, relations $\phi : T \rightarrowtail X \times Y$ that are *extensional*, $\sigma \circ \phi \circ \rho \le \phi$; *total*, $\rho \le \phi^\circ \circ \phi$; and *single-valued*, $\phi \circ \phi^\circ \le \sigma$;
- identities $\rho : (X, \rho) \to (X, \rho)$, and relational composition.

The functor $I : \mathcal C \to \mathrm{EC}(\mathcal C)$, $I(X) = (X, \delta_X)$ with $\delta_X$ the diagonal, sends $f$ to its graph, and is faithful. $\mathrm{EC}(\mathcal C)$ is exact, $I$ is an exact functor, and $I$ is universal: every exact functor from $\mathcal C$ to an exact category extends along $I$ to an exact functor on $\mathrm{EC}(\mathcal C)$, uniquely up to isomorphism.

**Definition.** Let $A$ be a partial combinatory algebra, in the sense of the [definition page](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md) (with $\mathsf s \cdot a \cdot b$ always defined and Kleene equality in the $\mathsf s$-axiom). Since the category $\mathbf{Ass}(A)$ of [assemblies](assemblies-over-a-partial-combinatory-algebra.md) is regular, one may form

$$
\mathbf{RT}(A) = \mathrm{EC}(\mathbf{Ass}(A)),
$$

the *standard realizability topos* on $A$. The *effective topos* is $\mathbf{Eff} = \mathbf{RT}(\mathcal K_1)$, for [Kleene's first model](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/kleene-first-model.md) $\mathcal K_1$.

The name records that $\mathbf{RT}(A)$ is an [elementary topos](../elementary-toposes/is-topos.md), although $\mathbf{Ass}(A)$ is not even exact; the source calls this non-trivial and refers to Freyd and Scedrov for a proof given for $\mathcal K_1$ that adapts to a general partial combinatory algebra. The functor $I : \mathbf{Ass}(A) \to \mathbf{RT}(A)$ is full and faithful and preserves exponentials, finite sums and the natural number object. The global-sections functor $\mathbf{RT}(A)(1, -)$ has the right adjoint $I \nabla$.

**Background remarks (not part of the definition).**

- Realizability toposes were introduced by Hyland, Johnstone and Pitts as categories of internal partial equivalence relations in realizability triposes. Several equivalent constructions are known; the definition above, as the exact completion of the regular category $\mathbf{Ass}(A)$ (the ex/reg completion), follows Carboni, Freyd and Scedrov.
- Frey describes $\mathbf{RT}(A)$ instead as the exact completion $\mathbf{PAsm}(A)_{\mathrm{ex}}$ of the finite-limit category of partitioned assemblies (the ex/lex completion), a result of Robinson and Rosolini for $\mathcal K_1$ that generalizes to all partial combinatory algebras. This description holds up to equivalence of categories and uses the axiom of choice. It is consistent with the definition above: with the axiom of choice, the projective objects of $\mathrm{EC}(\mathbf{Ass}(A))$ are, up to isomorphism, the images under $I$ of partitioned assemblies.
- Frey's theorems are stated for a more general notion of partial combinatory algebra, in which the $\mathsf s$-axiom holds only as a one-sided inequality; by a theorem of Faber and van Oosten every such algebra is isomorphic, in the category of partial combinatory algebras and applicative morphisms, to one satisfying the definition used here. This is an isomorphism in that category, not an identity of applicative structures.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [Kleene's first model is a partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/kleene-first-model.md)
- [Elementary topos](../elementary-toposes/is-topos.md)

## Proof depends on

None.

## Expansion

- Define a category to be regular when it has finite limits and coequalizers of kernel pairs and the pullback of a regular epimorphism along any morphism is a regular epimorphism (Longley, 1994, Definition 1.2.9).
- Define a functor between regular categories to be exact when it preserves finite limits and coequalizers of kernel pairs (Longley, 1994, Section 1.2.2, the paragraph after Proposition 1.2.12).
- Prove that $\mathbf{RT}(A)$ is an elementary topos (used without proof in Longley, 1994, the paragraph after Definition 1.3.7, citing Freyd and Scedrov, *Categories, Allegories*, §2.4).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public copies in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402): the [scanned PDF](https://era.ed.ac.uk/bitstreams/d89d1ffc-3313-4c63-b011-e8e7379f7b9f/download) and the [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download), whose page numbers agree; the report is also listed at the [LFCS report page](https://www.lfcs.inf.ed.ac.uk/reports/95/ECS-LFCS-95-332/). Page numbers are those printed in the thesis: the opening of Section 1.3 (p. 45; several equivalent constructions of $\mathbf{RT}(A)$, citing Hyland–Johnstone–Pitts, Carboni–Freyd–Scedrov and Robinson–Rosolini, and the choice to define it as the exact completion of $\mathbf{Ass}(A)$ following Carboni–Freyd–Scedrov); Definitions 1.3.1–1.3.3 and the remark that $\mathbf{Ass}(A)$ is not exact (p. 46); Remark 1.3.4, the faithful functor $I$, Proposition 1.3.5 and Theorem 1.3.6 (p. 47), the last two with proofs referred to Freyd and Scedrov, *Categories, Allegories*, §§2.16, 2.169; Definition 1.3.7, the remark that the topos property is non-trivial (proof referred to Freyd–Scedrov §2.4, given there for $\mathcal K_1$), Theorem 1.3.8 (proof referred to Hyland, *The effective topos*, 1982) and Proposition 1.3.9 (p. 48); Proposition 1.3.10 (p. 49); Propositions 2.4.9 and 2.4.10 (pp. 84–86; projectives of $\mathbf{RT}(A)$ are, up to isomorphism, images of projective assemblies, which are the assemblies with singleton realizer sets, using the axiom of choice).
- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2) (2 August 2018), whose numbering and pages are cited here: Introduction (p. 1; Hyland–Johnstone–Pitts, Robinson–Rosolini, and the remark that the distinction between the general and the traditional notion of PCA is immaterial for the characterizations, by Faber–van Oosten, Theorem 5.8); Definition 2.7 and the remark after it (pp. 5–6); Theorem 4.2 and the remark after it (p. 13; $\mathbf{RT}(A)$ is equivalent to the exact completion of $\mathbf{PAsm}(A)$; the result depends on the axiom of choice).
- E. Faber and J. van Oosten, *Effective operations of type 2 in PCAs*, Computability 5(2) (2016) 127–146, [doi:10.3233/COM-150048](https://doi.org/10.3233/COM-150048); read in [arXiv:1408.4984v1](https://arxiv.org/abs/1408.4984v1) (21 August 2014), whose numbering and pages are cited here: Definition 2.3 (p. 3; PCAs with the one-sided inequality), Definition 2.6 and the paragraph after it (p. 5; applicative morphisms, their preorder and the category of PCAs), and Section 5.4, Definition 5.7 and Theorem 5.8 (p. 19; every PCA is isomorphic to a strict PCA).
