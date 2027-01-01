# Undecidability of finitary integer solvability over equality atoms

Ghosh, Hofman and Lasota state in Theorem 19 that no algorithm decides the following problem, $\mathrm{FinIneqSolv}(\mathbb Z)$.

The input is an orbit-finite system of linear inequalities over equality atoms. Its row and column sets $B,C$ are orbit-finite, and its integer coefficient matrix $A$ on $B\times C$ and target $t$ on $B$ are finitely supported. Is there a vector $x:C\to\mathbb Z$ with only finitely many nonzero entries such that

$$
\sum_{c\in C} A(b,c)x(c)\geq t(b)\qquad (b\in B)?
$$

Empty index sets are allowed: an empty sum is zero and an empty row set imposes no conditions.

Use the finite orbit lists of [Orbit-finite systems of linear inequalities](orbit-finite-systems-of-linear-inequalities.md). This encoding requires the supplied finite set $T$ to support all four objects $B,C,A,t$, even when $B$ or $C$ is empty. Orbits are taken under permutations fixing $T$ pointwise. Each row or column orbit is a separate copy of the tuples of a given length of distinct atoms outside $T$, modulo its listed group of position permutations. The tables give one target per row orbit and one coefficient per product orbit.

For definiteness this page uses the following encoding. Number atoms and list positions from zero. Write lists in brackets with commas, and integers in binary with a minus sign for negatives and no leading zeros except for $0$ itself.

- The outer list contains $T$, the row and column orbit lists, the product representatives, then the target and coefficient tables. List $T$ without repetitions.
- Each row or column orbit is a pair $[a,G]$ of a representative tuple and the list of all elements of its group, each permutation given by its images in order.
- Each product representative $[[j,a],[k,b]]$ gives a row orbit index $j$, a column orbit index $k$ and tuples of the corresponding lengths. Within each tuple the atoms must be distinct and outside $T$. The tables follow row orbit order and product representative order, respectively.

For each pair of indices $j,k$, check coverage as follows. Record the cross-tuple equalities as the set of pairs of positions $(r,s)$ with $a_r=b_s$. Enumerate all partial matchings between the two sets of positions, meaning sets of pairs in which no position on either side occurs twice. Include the empty matching. Identify two matchings exactly when applying a listed row permutation to the first positions and a listed column permutation to the second positions carries one matching to the other. Require exactly one product representative for each resulting class. Malformed strings count as negative instances.

## Depends on

- [Orbit-finite systems of linear inequalities](orbit-finite-systems-of-linear-inequalities.md)
- [Orbit Finite](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Counter machines with simultaneous updates and zero tests](simultaneous-counter-instructions.md)
- [Undecidability of reachability for simultaneous zero-test instructions](undecidability-of-reachability-for-simultaneous-zero-test-instructions.md)
- [The degree constraints on atoms give a path and disjoint cycles](degree-constraints-on-atoms.md)

## Expansion

Complete the reduction in §9. The system must enforce nonnegativity by inequalities, assign one instruction to each internal path vertex and encode each counter on an edge by a sum of indicators indexed by a third distinct atom. Specify the endpoint constraints and the update equations. Supply a zero-test constraint that works on edges without excluding non-edges, and establish both directions of the run correspondence in Lemma 68, including the one-edge path for an empty run. In particular, the run-to-solution direction needs justification for non-edges in (49).

## Sources

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §2, pp. 6–7, Lemmas 9 and 10 (support, orbit representation and equality patterns for pairs of tuples before quotienting); §3, Definition 11 and pp. 8–9 (vectors and systems); §4, Theorem 19 and p. 12, input items (1)–(3) (statement and data); §9, pp. 28–31, (41)–(49) and Lemma 68 (intended reduction).
- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite Linear Programming*](https://doi.org/10.1145/3703909), *Journal of the ACM* 72(1), 2025, 39 pages (not read; unverified).
