# Casanova-Fagin-Papadimitriou: inclusion dependencies with FDs are not finitely axiomatizable

Inclusion dependencies alone are axiomatized by reflexivity, projection-and-permutation and transitivity, but once functional dependencies are added no system of inference rules with boundedly many premises is complete, either for finite or for unrestricted implication.

**Theorem (Casanova, Fagin and Papadimitriou, 1984).** An *inclusion dependency* is an expression $R[A_1, \dots, A_m] \subseteq S[B_1, \dots, B_m]$ with $m \ge 1$, the $A_i$ distinct attributes of $R$ and the $B_i$ distinct attributes of $S$; it holds in an instance if every tuple of $R$ projected on $A_1 \dots A_m$ occurs as a tuple of $S$ projected on $B_1 \dots B_m$. For $k \ge 1$, a set $\Gamma$ of dependencies is *closed under $k$-ary (finite, resp. unrestricted) implication* if every dependency implied by at most $k$ members of $\Gamma$ (over finite, resp. arbitrary, instances) belongs to $\Gamma$.

1. For inclusion dependencies alone, the rules of reflexivity ($R[X] \subseteq R[X]$), projection and permutation (from $R[A_1 \dots A_m] \subseteq S[B_1 \dots B_m]$ infer $R[A_{i_1} \dots A_{i_l}] \subseteq S[B_{i_1} \dots B_{i_l}]$ for distinct $i_1, \dots, i_l$) and transitivity are sound and complete, for finite and for unrestricted implication alike.
2. For every $k \ge 1$ there are sets of functional and inclusion dependencies closed under $k$-ary unrestricted implication but not under unrestricted implication, and likewise for finite implication. Hence for every $k$ there is no sound and complete $k$-ary axiomatization of functional and inclusion dependencies taken together, for unrestricted implication and for finite implication.

## Expansion

For part 1, let $\sigma = R[X] \subseteq S[Y]$ be underivable from a set $\Sigma$ of inclusion dependencies. Build a finite instance: put in $R$ a tuple $t$ with pairwise distinct values $a_A$ on the attributes $A \in X$ and a fixed value $0$ elsewhere; for every inclusion $R[X'] \subseteq T[Z']$ derivable from $\Sigma$ with $X' \subseteq X$ (up to the induced correspondence), put in $T$ the tuple carrying $t[X']$ on $Z'$ and $0$ elsewhere; and put the all-$0$ tuple in every relation. This instance is finite, and by the projection, permutation and transitivity rules it satisfies $\Sigma$, while no tuple of $S$ carries $t[X]$ on $Y$ because $\sigma$ is not derivable. This finite construction, rather than the chase with fresh values, which may not terminate (as for $R[2] \subseteq R[1]$ starting from $R(a, b)$), gives completeness for finite and unrestricted implication at once. For part 2, the paper constructs, for each $k$, sets mixing functional and inclusion dependencies in which a target dependency follows only by combining more than $k$ premises, and checks closure under $k$-ary implication in both semantics; the absence of $k$-ary axiomatizations follows because sound $k$-ary rules cannot leave a set closed under $k$-ary implication. This is distinct from the undecidability of implication for functional and inclusion dependencies, which is on its own page.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of inclusion dependencies and of finite versus unrestricted implication.
- The chase-based counterexample construction for underivable inclusion dependencies.
- The cardinality argument that makes cycles of functional and unary inclusion dependencies imply reversed inclusions in finite relations.

## Depends on

- [Entailment of functional dependencies](../functional-dependencies/entails.md)

## Proof depends on

- [Implication of inclusion dependencies is PSPACE-complete](implication-of-inclusion-dependencies-is-pspace-complete.md)
- [Finite and unrestricted implication of functional and inclusion dependencies are undecidable](implication-of-functional-and-inclusion-dependencies-is-undecidable.md)
- [Entailment of functional dependencies](../functional-dependencies/entails.md)

## Sources

- M. A. Casanova, R. Fagin and C. H. Papadimitriou, "Inclusion dependencies and their interaction with functional dependencies", Journal of Computer and System Sciences 28(1) (1984), pp. 29–59, [doi:10.1016/0022-0000(84)90075-8](https://doi.org/10.1016/0022-0000%2884%2990075-8) (complete axiomatization of inclusion dependencies and the non-existence of a k-ary axiomatization together with functional dependencies).
