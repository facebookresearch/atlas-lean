# Abo Khamis-Ngo-Suciu: PANDA and the polymatroid bound under degree constraints

For conjunctive queries and disjunctive Datalog rules under degree constraints, which include cardinalities and functional dependencies, output sizes are bounded by a polymatroid bound, and the PANDA algorithm computes outputs within that bound and runs within the degree-aware submodular width.

**Theorem (Abo Khamis, Ngo and Suciu, 2017).** Let $V$ be a finite set of variables. A *degree constraint* is a triple $(X, Y, N_{Y \mid X})$ with $X \subsetneq Y \subseteq V$ and an integer $N_{Y \mid X} \ge 1$, guarded by a relation of the query whose attributes contain $Y$; a database satisfies it if, in that relation, every value of $X$ extends to at most $N_{Y \mid X}$ values of $Y$. Cardinality constraints ($X = \emptyset$) and functional dependencies ($N_{Y \mid X} = 1$) are special cases. Assume every variable occurs in some cardinality-constrained relation (otherwise the bound below may be $+\infty$). A *polymatroid* on $V$ is a function $h : 2^V \to \mathbb R_{\ge 0}$ with $h(\emptyset) = 0$ that is monotone and submodular. A *disjunctive Datalog rule* has the form $B_1(\mathbf z_1) \vee \cdots \vee B_k(\mathbf z_k) \leftarrow \bigwedge_{R} R(\mathbf x_R)$, with $\mathbf z_j \subseteq V$; a *model* of it on a database $D$ is a tuple of relations $(T_1, \dots, T_k)$ such that every tuple of the body join has, for some $j$, its projection on $\mathbf z_j$ in $T_j$ (a full conjunctive query is the case $k = 1$, $\mathbf z_1 = V$). Let, with $\log = \log_2$,

$$
b = \sup \Big\{ \min_{j} h(\mathbf z_j) : h \text{ a polymatroid on } V,\ h(Y) - h(X) \le \log N_{Y \mid X} \text{ for every degree constraint} \Big\} .
$$

1. For every database $D$ satisfying the degree constraints, the rule has a model with $\lvert T_j \rvert \le 2^{b}$ for every $j$; for a full conjunctive query this gives $\lvert Q(D) \rvert \le 2^{b}$.
2. The PANDA algorithm computes such a model, with $\lvert T_j \rvert \le \tilde O(2^{b})$, in time $\tilde O(N + 2^{b})$, where $N$ is the input size and $\tilde O$ hides factors polylogarithmic in $N$ and depending on the query.
3. Consequently, a Boolean conjunctive query satisfying the degree constraints can be answered in time $\tilde O(N + N^{\mathrm{da\text{-}subw}})$, where $\mathrm{da\text{-}subw}$ is the degree-aware submodular width defined from these constraints; under cardinality constraints alone it is the submodular width.

## Expansion

For item 1 with $k = 1$: if $Q(D)$ is empty the bound holds trivially; otherwise the entropy function of the uniform distribution on $Q(D)$ is a polymatroid satisfying the degree constraints, and its value on $V$ is $\log \lvert Q(D) \rvert$. For disjunctive rules the bound concerns the existence of a small model, not the full body join: the proof bounds $\min_j h(\mathbf z_j)$ for entropic $h$ and constructs the model. For item 2, the bound is witnessed by a Shannon-flow inequality, a nonnegative combination of conditional entropy terms dominating the target; every such inequality has a proof sequence of elementary steps (submodularity, monotonicity, composition, decomposition), and PANDA interprets each step as a relational operation (join, projection, and partitioning a relation into heavy and light parts by degree), maintaining that every intermediate relation respects the bound. Item 3 runs PANDA on the family of disjunctive rules obtained from the tree decompositions of the query, the degree-aware submodular width being the corresponding minimax of $b$-type quantities.

Key unstated prerequisites needed before this node is ready for formalization:

- Polymatroids, entropic functions and Shannon-type inequalities, with logarithms in base two.
- Degree constraints, disjunctive Datalog rules and their models, and the polymatroid bound.
- Proof sequences for Shannon-flow inequalities and their relational interpretation in PANDA; degree-aware submodular width.

## Depends on

- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)

## Proof depends on

- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)
- [Worst-case optimal join algorithms (Generic-Join, NPRR, Leapfrog Triejoin)](../../join-processing/worst-case-optimal-join-algorithms.md)
- [Fractional hypertree decompositions and width](../fractional-hypertree-decompositions-and-width.md)

## Sources

- M. Abo Khamis, H. Q. Ngo and D. Suciu, "What do Shannon-type inequalities, submodular width, and disjunctive Datalog have to do with one another?", Proceedings of the 36th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2017), pp. 429–444, [doi:10.1145/3034786.3056105](https://doi.org/10.1145/3034786.3056105) (the polymatroid output bounds for disjunctive Datalog rules, proof sequences for Shannon-flow inequalities, the PANDA algorithm and the submodular-width runtime).
