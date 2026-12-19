# Arenas-Bertossi-Chomicki: consistent query answers via residue rewriting

A consistent answer to a query over a database violating integrity constraints is one true in every repair; an iterated residue rewriting of the query is sound for universal constraints, complete for literal queries under binary constraints that entail no ground literal, and finite under acyclicity.

**Theorem (Arenas, Bertossi and Chomicki, 1999).** Fix a relational schema, an infinite domain $D$ whose elements are named by constants, and built-in predicates (such as equality) with fixed extensions. Database instances are finite: each interprets the database predicates by finite relations over $D$. Let $IC$ be a finite, satisfiable set of universal integrity constraints in *standard format*, $\forall\big(\bigvee_{i=1}^m P_i(\bar x_i) \vee \bigvee_{i=1}^n \neg Q_i(\bar y_i) \vee \psi\big)$, with database atoms $P_i(\bar x_i)$, $Q_i(\bar y_i)$ over variables only and $\psi$ a formula over built-in predicates. For instances $r, r'$ let $\Delta(r, r')$ be the symmetric difference of their sets of ground database atoms. A *repair* of $r$ is an instance $r' \models IC$ such that no instance $r'' \models IC$ has $\Delta(r, r'') \subsetneq \Delta(r, r')$. A ground tuple $\bar t$ is a *consistent answer* to a query $Q(\bar x)$ in $r$, written $r \models_c Q(\bar t)$, if $r' \models Q(\bar t)$ for every repair $r'$ of $r$. For each database literal, its *residues* are the disjunctions of the remaining literals of each constraint containing the complementary literal, with the constraint's other variables universally quantified; $T_0(\varphi) = \varphi$, $T_{n+1}(L) = L \wedge \bigwedge_i T_n(R_i)$ for a literal $L$ with residues $R_1, \dots, R_r$, and $T_n$ acts literal-wise on formulas in prenex disjunctive normal form, leaving built-in atoms unchanged. Write $r \models T^\omega(Q(\bar t))$ if $r \models T_n(Q(\bar t))$ for every $n \ge 0$. Then:

1. (Soundness) If $Q(\bar x)$ is a query in prenex disjunctive normal form that is universal, or domain independent, and $r \models T^\omega(Q(\bar t))$, then $r \models_c Q(\bar t)$.
2. (Completeness for binary constraints) Suppose every constraint of $IC$ is *binary*, of the form $\forall(l_1(\bar x_1) \vee l_2(\bar x_2) \vee \psi(\bar x))$ with database literals $l_1, l_2$ (possibly the same literal, so constraints with one database literal are binary), and suppose that $IC$ alone entails no ground database literal: for every ground literal $l'(\bar a)$ some instance satisfies $IC$ but not $l'(\bar a)$. Then for every ground database literal $l(\bar t)$, $r \models_c l(\bar t)$ implies $r \models T^\omega(l(\bar t))$. Finiteness of $T^\omega$ is not assumed.
3. (Syntactic finiteness) Call $IC$ *acyclic* if there is a function $f$ from predicate names and their negations to $\mathbb N$ such that, for every constraint with literals $l_1, \dots, l_k$ and all $i \ne j$, $f(\neg l_i) > f(l_j)$, where $\neg l_i$ is the complementary literal. Then $IC$ is acyclic if and only if, for every literal name $l$, there is an $n$ with $T_n(l(\bar x))$ and $T_{n+1}(l(\bar x))$ syntactically identical. Every set of functional dependencies is acyclic.

When parts 2 and 3 both apply, the consistent answers to a literal query are exactly the answers to the single first-order formula $T_n(l(\bar x))$ for that $n$.

## Expansion

The no-definite-literal hypothesis in part 2 is necessary. Take $IC = \{\forall x\,(P(x) \vee x \ne a)\}$, a binary constraint in standard format (with $l_1 = l_2 = P(x)$ and the constant pushed into the built-in part), which entails the ground literal $P(a)$. In the empty instance the only repair is $\{P(a)\}$, so $P(a)$ is a consistent answer; but $P$ occurs only positively, so $P(a)$ has no residues, $T_n(P(a)) = P(a)$ for every $n$, and this fails in the input. Repairs here are symmetric-difference minimal, allowing insertions as well as deletions, unlike the deletion-only repairs used for primary keys elsewhere on the graph; that theory is not used. Termination is a separate matter and is not implied by binarity: part 3 gives a syntactic criterion, and the source also gives semantic finiteness for uniform constraints (its Theorem 5) and an instance-based finiteness result for domain-independent queries (its Theorem 7). For queries that are not conjunctions of literals completeness fails in general: under the key constraint $P(x, y) \wedge P(x, z) \to y = z$ with facts $P(a, b), P(a, c)$, the query $\exists x P(a, x)$ holds in both repairs, but its rewriting does not hold in the instance.

Soundness (proved from the source's appendix Lemmas 4 and 5) shows that if $\bar t$ satisfies every iterated residue in $r$, then no repair can remove a positive literal of $Q(\bar t)$ or add a negated one: such a change would be justified only by a violated constraint whose residue is satisfied, contradicting minimality of $\Delta$. Completeness is the binary case of the source's general completeness theorem. If $r \not\models T_n(l(\bar t))$ for some $n$, then the failing residues determine a set of changes that is consistent with $IC$, using the no-definite-literal hypothesis, and minimizing it gives a repair that falsifies $l(\bar t)$. The acyclicity criterion is proved by bounding the depth of residue chains with the ranking $f$.

Key unstated prerequisites needed before this node is ready for formalization:

- Finite instances over an infinite named domain with fixed built-ins, symmetric-difference minimal repairs, and consistent answers.
- Standard-format universal constraints, residues of literals, and the operators $T_n$ on prenex disjunctive normal forms.
- Domain independence and universality of queries, used in the soundness theorem.
- The construction of a falsifying repair from a failing residue chain under binary constraints that entail no ground literal.
- The ranking argument for acyclic constraint sets and the syntactic fixpoint of $T_n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Arenas, L. Bertossi and J. Chomicki, "Consistent query answers in inconsistent databases", Proceedings of the 18th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 1999), pp. 68–79, [doi:10.1145/303976.303983](https://doi.org/10.1145/303976.303983); numbering follows the author copy [https://www.cs.toronto.edu/~marenas/publications/pods99.pdf](https://www.cs.toronto.edu/~marenas/publications/pods99.pdf) (Definitions 2–4, 7, 8 and 9–10; Theorem 1 for part 1; §5.1, Definitions 11–12 and Theorem 2 for part 2; §6.1, Definitions 13–14, Theorem 4 and Corollary 3 for part 3; Example 16 for the failure on non-literal queries).
