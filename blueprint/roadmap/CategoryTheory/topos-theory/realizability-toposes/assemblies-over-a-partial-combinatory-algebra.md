# Assemblies, modest sets and partitioned assemblies

Assemblies are sets whose elements carry machine-level codes from a partial combinatory algebra; maps between them must be implemented by an element of the algebra. They are the basic building blocks of realizability toposes.

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md) with application $a \cdot b$, and write $\mathsf i = \mathsf s \mathsf k \mathsf k$, so that $\mathsf i \cdot a = a$.

**Definition.**

1. An *assembly* $X$ on $A$ is a set $|X|$ together with a function assigning to each $x \in |X|$ a non-empty set $\|x\|_X \subseteq A$ of *realizers* of $x$.
2. A function $f : |X| \to |Y|$ is *tracked* by $r \in A$ if for all $x \in |X|$ and $a \in \|x\|_X$, $r \cdot a$ is defined and $r \cdot a \in \|f(x)\|_Y$. A *morphism* $X \to Y$ is a function $|X| \to |Y|$ tracked by some $r \in A$. Assemblies and morphisms form the category $\mathbf{Ass}(A)$; identities are tracked by $\mathsf i$.
3. An assembly is a *modest set* if distinct elements have disjoint sets of realizers: $x \neq x'$ implies $\|x\|_X \cap \|x'\|_X = \emptyset$. Modest sets form a full subcategory $\mathbf{Mod}(A)$.
4. A *partitioned assembly* is a pair $(I, \varphi)$ of a set $I$ and a function $\varphi : I \to A$, that is, an assembly in which each element has exactly one realizer. A morphism $(I, \varphi) \to (J, \psi)$ is a function $f : I \to J$ such that for some $a \in A$, $a \cdot \varphi(i)$ is defined and equals $\psi(f(i))$ for every $i \in I$. They form the category $\mathbf{PAsm}(A)$, the full subcategory of $\mathbf{Ass}(A)$ on assemblies whose realizer sets are singletons.

For the first Kleene algebra $\mathcal K_1$, whose elements are codes of partial recursive functions, assemblies are also called $\omega$-sets. A morphism of modest sets is determined by any of its trackers, so modest sets behave like data types whose values are recovered from their codes.

**Structure.** $\mathbf{Mod}(A)$ and $\mathbf{Ass}(A)$ are cartesian closed, have finite limits, finite sums and a natural number object, and are regular categories: they have finite limits and coequalizers of kernel pairs, and regular epimorphisms are stable under pullback. The inclusion $\mathbf{Mod}(A) \hookrightarrow \mathbf{Ass}(A)$ preserves all this structure. The *underlying-set* functor $\Gamma : \mathbf{Ass}(A) \to \mathbf{Set}$, $\Gamma X = |X|$, is naturally isomorphic to the global-sections functor $\mathbf{Ass}(A)(1, -)$. It is left adjoint to $\nabla : \mathbf{Set} \to \mathbf{Ass}(A)$, where $|\nabla S| = S$ and $\|s\| = A$ for every $s \in S$, and $\Gamma \nabla = \mathrm{id}$.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)

## Proof depends on

None.

## Sources

- [J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994 (also issued as report ECS-LFCS-95-332)](https://era.ed.ac.uk/handle/1842/402): Definition 1.1.3 and Remarks 1.1.4 (p. 30); Definition 1.2.1, Remarks 1.2.2 (p. 38); Definition 1.2.3 and Proposition 1.2.4 (p. 39); Propositions 1.2.6–1.2.8 (p. 40); Definition 1.2.9 and Proposition 1.2.10 (p. 41) with Proposition 1.2.11 (p. 42); Definitions 1.2.13–1.2.14 and Proposition 1.2.15 (pp. 43–44).
- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Definition 2.8 (p. 6) and Definition 3.1 with the remark after it identifying the category with the traditional partitioned assemblies (p. 8). Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
