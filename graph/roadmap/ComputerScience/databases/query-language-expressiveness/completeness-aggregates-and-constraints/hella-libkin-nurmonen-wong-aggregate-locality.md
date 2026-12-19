# Hella-Libkin-Nurmonen-Wong: first-order logic with aggregates is Hanf-local

Every query on finite relational structures that is definable in the counting logic extended with all aggregate operators over the rationals, a logic into which the standard aggregates of SQL translate, is Hanf-local and Gaifman-local, so connectivity and transitive closure are not definable in it.

**Theorem (Hella, Libkin, Nurmonen and Wong, 2001).** Consider two-sorted structures consisting of a finite relational structure $\mathfrak{A}$ over a relational vocabulary (the first sort, with no order or other built-in relations) and the second sort $\mathbb{Q}$, with no functions or relations connecting the two sorts other than those definable below. The logic $\mathcal{L}_{\mathrm{aggr}}$ has first-sort variables and numeric variables; numeric terms are built from numeric variables and constants by arbitrary functions $\mathbb{Q}^n \to \mathbb{Q}$, from counting terms $\#\bar y.\varphi$ (the number of tuples $\bar y$ of first-sort elements satisfying $\varphi$), and from aggregate terms $\mathrm{Aggr}_{\mathcal{F}}\, \bar y.(\varphi(\bar y), t(\bar y))$, which apply an aggregate operator $\mathcal{F}$, mapping finite multisets of rationals to rationals, to the multiset of values $t(\bar b)$ over the first-sort tuples $\bar b$ satisfying $\varphi$; atomic formulas are first-sort atoms and equalities and arbitrary predicates on $\mathbb{Q}^n$ applied to numeric terms; formulas are closed under Boolean connectives and quantification over both sorts, numeric quantifiers ranging over $\mathbb Q$. Let $\varphi(x_1, \dots, x_k)$ be an $\mathcal{L}_{\mathrm{aggr}}$ formula whose free variables are of the first sort. Then the query $\mathfrak{A} \mapsto \{\bar a : \mathfrak{A} \models \varphi(\bar a)\}$ is Hanf-local: there is $d \ge 0$ such that for all finite structures $\mathfrak{A}, \mathfrak{B}$ and $k$-tuples $\bar a, \bar b$, if there is a bijection $f : A \to B$ such that, for every $c \in A$, the $d$-neighbourhood of $(\bar a, c)$ in the Gaifman graph of $\mathfrak{A}$ is isomorphic, by an isomorphism sending $\bar a c$ to $\bar b f(c)$, to the $d$-neighbourhood of $(\bar b, f(c))$ in $\mathfrak{B}$, then $\mathfrak{A} \models \varphi(\bar a)$ iff $\mathfrak{B} \models \varphi(\bar b)$. Consequently the query is Gaifman-local, and neither connectivity of finite graphs nor transitive closure is definable in $\mathcal{L}_{\mathrm{aggr}}$. Locality fails if functions from numbers to first-sort elements, or an order on the first sort, are added.

## Expansion

The proof translates $\mathcal{L}_{\mathrm{aggr}}$, on the first sort, into the infinitary counting logic $\mathcal{L}^*_{\infty\omega}(\mathbf{C})$ restricted to formulas of finite rank. A numeric quantifier becomes an infinitary disjunction or conjunction over all rationals, and a numeric term $t$ is represented by the family of formulas $\theta_{t, q}$ expressing $t = q$ for each $q \in \mathbb{Q}$. An aggregate over tuples is determined by the multiset of values, which is in turn determined by the numbers $\#\bar y.(\varphi \wedge \theta_{t, q})$ for all $q$; these are expressed with counting quantifiers $\exists^{\ge i} \bar y$ over tuples, so the aggregate term becomes an infinitary Boolean combination over all possible finite multisets, and the translation keeps the rank finite. Hanf locality of finite-rank formulas of $\mathcal{L}^*_{\infty\omega}(\mathbf{C})$ is proved with a bijective Ehrenfeucht–Fraïssé game on neighbourhood types; Gaifman locality follows, and connectivity is refuted by comparing one long cycle with two disjoint cycles of half the length.

Key unstated prerequisites needed before this node is ready for formalization:

- The two-sorted syntax and semantics of aggregate logic, with counting and aggregate terms over tuples, and of the infinitary counting logic of finite rank.
- Hanf locality, Gaifman locality, and the theorem that Hanf-local queries are Gaifman-local.
- The bijective game characterizing equivalence in infinitary counting logic.

## Depends on

- [Connectivity is not first-order definable on finite graphs](../connectivity-is-not-first-order-definable-on-finite-graphs.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Proof depends on

- [Connectivity is not first-order definable on finite graphs](../connectivity-is-not-first-order-definable-on-finite-graphs.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Sources

- L. Hella, L. Libkin, J. Nurmonen and L. Wong, "Logics with aggregate operators", Journal of the ACM 48(4) (2001), pp. 880–907, [doi:10.1145/502090.502100](https://doi.org/10.1145/502090.502100) (locality theorem for the aggregate logic and its corollaries for SQL-like languages).
