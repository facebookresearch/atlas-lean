# Chomicki-Marcinkowski: complexity of repair checking and consistent query answering

For deletion-based repairs, consistent answers to quantifier-free queries under denial constraints are polynomial, a single key dependency can make conjunctive query answering coNP-complete, and with functional and inclusion dependencies repair checking is coNP-complete and consistent answering Pi2p-complete.

**Theorem (Chomicki and Marcinkowski, 2005).** Let $IC$ be a finite set of integrity constraints. A *repair* of a finite database $r$ is a maximal subset $r' \subseteq r$ satisfying $IC$ (repairs only delete tuples). *Repair checking* asks, given $r$ and $r' \subseteq r$, whether $r'$ is a repair; *consistent query answering* for a sentence $\Phi$ asks, given $r$, whether $\Phi$ holds in every repair of $r$. Complexity is data complexity: $IC$ and $\Phi$ are fixed.

1. For every finite set of denial constraints and every quantifier-free sentence $\Phi$ (a Boolean combination of ground atoms), consistent query answering is in polynomial time. Writing $\Phi$ in conjunctive normal form, $\Phi$ holds in every repair iff for each clause no repair makes all of its literals false simultaneously; for example, for two tuples $a, b$ with the same key, $a \vee b$ holds in every repair although each disjunct fails in some repair.
2. For every finite set of denial constraints and every conjunctive query, consistent query answering is in $\mathsf{coNP}$; and there are a single key dependency and a fixed Boolean conjunctive query for which it is $\mathsf{coNP}$-complete.
3. For every finite set of functional dependencies together with an acyclic set of inclusion dependencies, repair checking is in polynomial time (consistent query answering for conjunctive queries remains $\mathsf{coNP}$-hard in this setting by item 2).
4. For every finite set of functional and inclusion dependencies, repair checking is in $\mathsf{coNP}$ and consistent query answering for every fixed first-order sentence is in $\Pi_2^p$; and there are fixed sets of functional and inclusion dependencies, and a fixed conjunctive query, for which repair checking is $\mathsf{coNP}$-complete and consistent query answering is $\Pi_2^p$-complete.

## Expansion

For item 1, a clause $\ell_1 \vee \cdots \vee \ell_k$ fails in some repair iff there is a repair containing the facts $f$ with $\neg f$ among the $\ell_i$ and omitting the facts $f$ with $f$ among the $\ell_i$; for denial constraints a repair is a maximal independent set of the conflict hypergraph, and the condition asks for a consistent set containing the first group of facts in which every fact of the second group is excluded by a conflict; since $k$ is fixed, one guesses for each excluded fact a conflicting hyperedge, of bounded size, checks consistency, and extends greedily to a maximal consistent set, all in polynomial time. The $\mathsf{coNP}$ upper bound in item 2 guesses a repair falsifying the query, and hardness for a key dependency reduces monotone 3-SAT: the choice of one tuple per key group encodes a truth assignment and the query detects an unsatisfied clause. For item 3, with acyclic inclusion dependencies maximality can be tested by propagating forced deletions along the acyclic dependency graph. For item 4, with arbitrary inclusion dependencies maximality of $r'$ is a universal condition over supersets, giving $\mathsf{coNP}$ for repair checking and $\Pi_2^p$ for answering, with hardness from SAT and from $\forall\exists$ quantified Boolean formulas.

Key unstated prerequisites needed before this node is ready for formalization:

- Deletion-based repairs and the conflict hypergraph of denial constraints.
- The monotone 3-SAT reduction for a key dependency.
- $\Pi_2^p$-completeness of $\forall\exists$ quantified Boolean formulas.

## Depends on

- [Repairs and consistent query answering under primary keys](repairs-and-consistent-query-answering-under-primary-keys.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The universal levels of the polynomial hierarchy](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Repairs and consistent query answering under primary keys](repairs-and-consistent-query-answering-under-primary-keys.md)
- [Arenas-Bertossi-Chomicki: consistent query answers via residue rewriting](arenas-bertossi-chomicki-consistent-answers.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The universal levels of the polynomial hierarchy](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Sources

- J. Chomicki and J. Marcinkowski, "Minimal-change integrity maintenance using tuple deletions", Information and Computation 197(1–2) (2005), pp. 90–121, [doi:10.1016/j.ic.2004.04.007](https://doi.org/10.1016/j.ic.2004.04.007) (the polynomial results for denial constraints and acyclic inclusion dependencies, the coNP-completeness for a key dependency, and the coNP- and Pi2p-completeness for arbitrary functional and inclusion dependencies).
- J. Chomicki and J. Marcinkowski, "Minimal-change integrity maintenance using tuple deletions", arXiv preprint of the paper above, [https://arxiv.org/abs/cs/0212004](https://arxiv.org/abs/cs/0212004) (Theorems 2, 4, 7, 11 and 12).
