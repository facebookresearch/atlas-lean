# The standard realizability topos over a partial combinatory algebra

The realizability topos over a partial combinatory algebra is obtained from its assemblies by formally adding quotients of all equivalence relations. Over Kleene's first algebra it is Hyland's effective topos.

**Exact categories.** In a category with pullbacks, an *equivalence relation* on $X$ is a relation $\rho : R \rightarrowtail X \times X$ that is reflexive, symmetric and transitive in the relational calculus. A regular category is *exact* if every equivalence relation is the kernel pair of some morphism. Relations in a regular category compose; below $\circ$ is relational composition, applied right to left, $\phi^\circ$ is the opposite relation, and $\le$ is inclusion of subobjects.

**Exact completion of a regular category.** For a regular category $\mathcal C$, the category $\mathrm{EC}(\mathcal C)$ has

- as objects, pairs $(X, \rho)$ with $\rho$ an equivalence relation on an object $X$ of $\mathcal C$;
- as morphisms $(X, \rho) \to (Y, \sigma)$, relations $\phi : T \rightarrowtail X \times Y$ that are *extensional*, $\sigma \circ \phi \circ \rho \le \phi$; *total*, $\rho \le \phi^\circ \circ \phi$; and *single-valued*, $\phi \circ \phi^\circ \le \sigma$;
- identities $\rho : (X, \rho) \to (X, \rho)$, and relational composition.

The functor $I : \mathcal C \to \mathrm{EC}(\mathcal C)$, $I(X) = (X, \delta_X)$ with $\delta_X$ the diagonal, sends $f$ to its graph. $\mathrm{EC}(\mathcal C)$ is exact, $I$ is an exact functor, and $I$ is universal: every exact functor from $\mathcal C$ to an exact category extends along $I$ to an exact functor on $\mathrm{EC}(\mathcal C)$, uniquely up to isomorphism.

**Definition.** Let $A$ be a partial combinatory algebra. Since the category $\mathbf{Ass}(A)$ of [assemblies](assemblies-over-a-partial-combinatory-algebra.md) is regular, one may form

$$
\mathbf{RT}(A) = \mathrm{EC}(\mathbf{Ass}(A)),
$$

the *standard realizability topos* on $A$. The *effective topos* is $\mathbf{Eff} = \mathbf{RT}(\mathcal K_1)$, for [Kleene's first model](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/kleene-first-model.md) $\mathcal K_1$.

The name records a theorem of Hyland, Johnstone and Pitts: $\mathbf{RT}(A)$ is an [elementary topos](../elementary-toposes/is-topos.md), although $\mathbf{Ass}(A)$ is not even exact. Hyland, Johnstone and Pitts built it from a realizability tripos rather than as an exact completion. Through the embedding $I$, assemblies sit inside $\mathbf{RT}(A)$ fully, together with their exponentials, finite sums and natural number object. The global-sections functor $\mathbf{RT}(A)(1, -)$ has the right adjoint $I \nabla$.

## Depends on

- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [Kleene's first model is a partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/kleene-first-model.md)
- [Elementary topos](../elementary-toposes/is-topos.md)

## Proof depends on

None.

## Expansion

- Construct the exact completion of assemblies and relate this presentation to the tripos-to-topos construction; separate the proof that it satisfies the elementary topos axioms from the description of its objects.

## Sources

- [J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994 (also issued as report ECS-LFCS-95-332)](https://era.ed.ac.uk/handle/1842/402): Definitions 1.3.1–1.3.3, Remark 1.3.4, Proposition 1.3.5 and Theorem 1.3.6 (pp. 46–47), the last two with proofs referred to Freyd and Scedrov, *Categories, Allegories*, §§2.16, 2.169; Definition 1.3.7, the remark that the topos property is non-trivial (proof referred to Freyd–Scedrov §2.4), Theorem 1.3.8 (proof referred to Hyland, *The effective topos*, 1982) and Proposition 1.3.9 (p. 48).
- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Introduction (p. 1), on the original tripos-theoretic construction of Hyland, Johnstone and Pitts. Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
