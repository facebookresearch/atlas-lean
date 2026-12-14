# Fagin-Kolaitis-Popa-Tan: composing schema mappings with second-order tgds

Compositions of schema mappings given by source-to-target tgds need not be definable by such tgds or even in least fixed-point logic, but they are always definable by second-order tgds, the smallest class containing the tgds and closed under conjunction and composition.

**Theorem (Fagin, Kolaitis, Popa and Tan, 2005).** A schema mapping from schema $\mathbf{S}$ to schema $\mathbf{T}$ given by a finite set of source-to-target tgds (st-tgds) $\forall \bar x\,(\varphi_{\mathbf{S}}(\bar x) \to \exists \bar y\, \psi_{\mathbf{T}}(\bar x, \bar y))$ denotes the set of pairs $(I, J)$ of finite instances (source instances over constants, target instances possibly with labelled nulls) satisfying them; composition is relational composition of these sets. A *second-order tgd* (SO-tgd) is a sentence

$$
\exists f_1 \dots \exists f_m \Big( \forall \bar x_1\, (\varphi_1 \to \psi_1) \wedge \dots \wedge \forall \bar x_n\, (\varphi_n \to \psi_n) \Big),
$$

where each $\varphi_i$ is a conjunction of relational atoms $S(y_1, \dots, y_k)$ over $\mathbf S$ with variables $y_j$ from $\bar x_i$ and of equalities $t = t'$ between terms built from $\bar x_i$ and the function symbols $f_1, \dots, f_m$; each $\psi_i$ is a conjunction of atoms $T(t_1, \dots, t_l)$ over $\mathbf T$ with such terms; and every variable of $\bar x_i$ occurs in some relational atom of $\varphi_i$ (range restriction). The function symbols are interpreted as functions on the set of values (constants and nulls).

1. The composition of a mapping given by full st-tgds (no existential quantifiers) with a mapping given by st-tgds is definable by a finite set of st-tgds.
2. For $M_{12}$ given by $\mathrm{Emp}(e) \to \exists m\, \mathrm{Rep}(e, m)$ and $M_{23}$ given by $\mathrm{Rep}(e, m) \to \mathrm{Mgr}(e, m)$ and $\mathrm{Rep}(e, e) \to \mathrm{SelfMgr}(e)$, the composition is defined by the SO-tgd $\exists f\, (\forall e\, (\mathrm{Emp}(e) \to \mathrm{Mgr}(e, f(e))) \wedge \forall e\, (\mathrm{Emp}(e) \wedge e = f(e) \to \mathrm{SelfMgr}(e)))$ and is not definable by any finite or infinite set of st-tgds. There are also mappings given by st-tgds whose composition has an $\mathsf{NP}$-complete membership problem, and which is therefore not definable in least fixed-point logic unless $\mathsf{P} = \mathsf{NP}$.
3. Every finite set of st-tgds is equivalent to an SO-tgd; SO-tgds are closed under conjunction and composition; and every SO-tgd is equivalent to the composition of a finite chain of mappings each given by finitely many st-tgds. Hence SO-tgds form, up to logical equivalence, the smallest class containing the st-tgd mappings and closed under composition. The equalities are essential: the composition in item 2 is not definable by an SO-tgd without equalities.
4. For each fixed SO-tgd, the chase, in which the function symbols are interpreted as Skolem terms treated as nulls and equalities between terms are evaluated syntactically, produces a universal solution for every source instance in time polynomial in the instance (data complexity).

## Expansion

Item 1 unfolds the full st-tgds of the first mapping into the bodies of the second. In item 2, a pair $(I, K)$ is in the composition iff some choice of managers $f(e)$ makes $K$ contain $\mathrm{Mgr}(e, f(e))$ for all employees and $\mathrm{SelfMgr}(e)$ whenever $f(e) = e$; the condition depends on whether the chosen value equals $e$, which st-tgds, being unable to compare an existentially chosen value with a universally quantified one, cannot express. For item 3, the existential variables of st-tgds are Skolemized into function symbols; composing substitutes the Skolem terms of the first mapping for the variables of the second mapping's bodies, and the equalities record unifications between such terms, which is why they cannot be dropped. Minimality needs, beyond closure, the decomposition of each SO-tgd into a chain of st-tgd mappings, obtained by introducing intermediate schemas that materialize the graphs of the functions and the equality tests. Item 4 evaluates the Skolem terms on the finite source instance: for a fixed SO-tgd there are polynomially many term instances, each becoming a null.

Key unstated prerequisites needed before this node is ready for formalization:

- Schema mappings, their composition, and universal solutions in data exchange.
- The syntax and semantics of SO-tgds with range restriction and equalities, and Skolemization of st-tgds.
- The chase with Skolem terms and the decomposition of SO-tgds into chains of st-tgd mappings.

## Depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Tuple- and equality-generating dependencies and the chase](../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Tuple- and equality-generating dependencies and the chase](../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- R. Fagin, P. G. Kolaitis, L. Popa and W.-C. Tan, "Composing schema mappings: second-order dependencies to the rescue", ACM Transactions on Database Systems 30(4) (2005), pp. 994–1055, [doi:10.1145/1114244.1114249](https://doi.org/10.1145/1114244.1114249) (the definability, complexity, closure and chase results stated in the abstract).
