# Baader-Brandt-Lutz: subsumption in EL++ is polynomial

Subsumption with respect to CBoxes in EL++, which adds bottom, nominals, p-admissible concrete domains and complex role inclusions to EL, is decidable in polynomial time, while adding negation, disjunction, number restrictions or non-convex concrete domains makes it EXPTIME-hard.

**Theorem (Baader, Brandt and Lutz, 2005).** A *concrete domain* $\mathcal D$ consists of a set and a set of predicates on it; *features* $f_1, f_2, \dots$ are functional maps from the abstract domain to concrete values. $\mathcal{EL}^{++}(\mathcal{D}_1, \dots, \mathcal{D}_n)$ has concepts built from $\top$, $\bot$, concept names, nominals $\{a\}$, conjunction $C \sqcap D$, existential restriction $\exists r.C$ and concrete-domain concepts $p(f_1, \dots, f_k)$ for a predicate $p$ of some $\mathcal D_j$ and features $f_1, \dots, f_k$; a constraint box (CBox) is a finite set of general concept inclusions $C \sqsubseteq D$ and role inclusions $r_1 \circ \dots \circ r_k \sqsubseteq r$. A concrete domain is *p-admissible* if (i) satisfiability and implication of conjunctions of its atoms are decidable in polynomial time, and (ii) it is *convex*: whenever a conjunction of atoms $p(f_1, \dots, f_k)$ implies a disjunction of such atoms, it implies one of the disjuncts (a logical property of the predicate language, not geometric convexity).

1. (Theorem 4) If $\mathcal{D}_1, \dots, \mathcal{D}_n$ are p-admissible, subsumption in $\mathcal{EL}^{++}(\mathcal{D}_1, \dots, \mathcal{D}_n)$ with respect to CBoxes is decidable in polynomial time.
2. Subsumption with respect to general TBoxes is $\mathsf{EXPTIME}$-complete in the extensions of $\mathcal{EL}$ with atomic negation (Theorem 6), with disjunction (Theorem 7), with at-least restrictions $(\ge 2\, r)$, and with functional restrictions $(\le 1\, r)$, and in $\mathcal{FL}_0$ with general TBoxes; for every non-convex concrete domain $\mathcal D$, subsumption in $\mathcal{EL}(\mathcal{D})$ is $\mathsf{EXPTIME}$-hard (Theorem 9); and with inverse roles it is $\mathsf{PSPACE}$-hard (Theorem 10), an upper bound not being claimed there.

## Expansion

The polynomial algorithm normalizes the CBox into axioms of bounded shape and saturates, for each concept name $C$, the set $S(C)$ of its subsumers and, for each role $r$, a relation $R(r)$ between concept names, by completion rules CR1 to CR11. Besides the rules for conjunction and existential restrictions, CR5 propagates $\bot$ backwards along $R(r)$, CR6 merges $S(D)$ into $S(C)$ when both contain the same nominal $\{a\}$ and $D$ is reachable from $C$ (or from an individual) through role edges, CR7 and CR8 add $\bot$ or an implied concrete-domain atom when the conjunction of the concrete-domain atoms in $S(C)$ is unsatisfiable in, respectively implies an atom of, some $\mathcal D_j$, CR9 handles features shared between different concrete domains, and CR10 and CR11 handle role inclusions and compositions. Each rule applies polynomially often in polynomial time, and $A \sqsubseteq B$ holds iff $B \in S(A)$ or $\bot \in S(A)$ (or $\bot \in S(\{a\})$ for some nominal). Convexity makes CR8 complete: a non-convex domain would require case distinctions, which is exactly what the $\mathsf{EXPTIME}$ lower bound of Theorem 9 exploits by simulating disjunction. The other hardness results reduce from $\mathcal{ALC}$ with general TBoxes, or for inverse roles from $\mathcal{ALE}$ with primitive TBoxes.

Key unstated prerequisites needed before this node is ready for formalization:

- Normal forms for $\mathcal{EL}^{++}$ CBoxes and the completion rules with their soundness and completeness.
- p-admissible (convex, polynomially decidable) concrete domains.
- $\mathsf{EXPTIME}$-hardness of $\mathcal{ALC}$ with general TBoxes and its simulation in each extension.

## Depends on

- [EL concepts and TBoxes](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [EL concepts and TBoxes](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md)
- [ALC concept satisfiability with respect to general TBoxes is EXPTIME-hard](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-hard.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- F. Baader, S. Brandt and C. Lutz, "Pushing the EL envelope", Proceedings of the 19th International Joint Conference on Artificial Intelligence (IJCAI 2005), pp. 364–369, [https://www.ijcai.org/Proceedings/05/Papers/0372.pdf](https://www.ijcai.org/Proceedings/05/Papers/0372.pdf) (Theorem 4 for the polynomial upper bound; Theorems 6, 7, 8, 9, 10, 11 and 12 for the hardness results).
