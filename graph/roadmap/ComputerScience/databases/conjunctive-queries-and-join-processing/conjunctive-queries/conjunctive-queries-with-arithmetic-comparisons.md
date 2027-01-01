# Conjunctive queries with arithmetic comparisons

Fix a relational schema whose attribute values are drawn from the densely totally ordered domain $(\mathbb{Q}, <)$ of rational numbers. A conjunctive query with arithmetic comparisons (also called a conjunctive query with built-in comparison atoms) over the schema is a rule

$$\mathrm{Answer}(\bar x) \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n), c_1, \dots, c_m$$

with $n \ge 1$ and $m \ge 0$, where each $R_k(\bar u_k)$ is a relational atom whose arguments are variables or rational constants (the relational core of the query), $\bar x$ is a tuple of head variables each occurring in some $\bar u_k$, and each $c_j$ is an arithmetic comparison atom of the form $t_j \mathrel{\theta_j} t'_j$ with $\theta_j \in \{=, \ne, <, \le\}$ (with $>$ and $\ge$ written by swapping arguments) whose terms $t_j, t'_j$ are variables or rational constants. The query is safe: every variable occurring in $\bar x$ or in any comparison atom $c_j$ occurs in at least one relational atom $R_k(\bar u_k)$. A query with empty head tuple $\bar x$ is Boolean; a query with $m = 0$ is comparison-free.

On a finite database $D$ over $\mathbb{Q}$, the answer set $Q(D)$ consists of all tuples $\eta(\bar x)$ over all assignments $\eta$ from the variables of $Q$ to $\mathbb{Q}$, extended as the identity on rational constants, that map every relational atom $R_k(\bar u_k)$ to a fact of $D$ and satisfy $\eta(t_j) \mathrel{\theta_j} \eta(t'_j)$ in $(\mathbb{Q}, <)$ for every $j \in \{1, \dots, m\}$ (for a Boolean query, $Q(D)$ contains the empty tuple if such an assignment exists and is empty otherwise). For two such queries $Q_1, Q_2$ of the same head arity over the same schema, $Q_1$ is contained in $Q_2$, written $Q_1 \subseteq Q_2$, if $Q_1(D) \subseteq Q_2(D)$ for every finite database $D$ over $\mathbb{Q}$; they are equivalent if $Q_1 \subseteq Q_2$ and $Q_2 \subseteq Q_1$.

## Depends on

- [Answers of a conjunctive query](answers-of-a-conjunctive-query.md)

## Sources

- A. Klug, "On conjunctive queries containing inequalities", Computer Sciences Technical Report #477, University of Wisconsin-Madison, May 1982, <https://research.cs.wisc.edu/techreports/1982/TR477.pdf>, Section 2 (pp. 3-6, formulated with $\{=, <, \le\}$; published in *Journal of the ACM* 35(1), 1988, pp. 146-160 (not read; unverified)).
- A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, "Answering queries using views", *Proceedings of the 14th ACM Symposium on Principles of Database Systems (PODS)*, 1995, pp. 95-104, <https://doi.org/10.1145/212433.220198> (authors' copy at <https://ftp.cs.toronto.edu/db/papers/pods95LMSS.ps.Z>), Section 2 (p. 96).
- F. Afrati, C. Li and P. Mitra, "On containment of conjunctive queries with arithmetic comparisons", *Advances in Database Technology (EDBT 2004)*, LNCS 2992, Springer, 2004, pp. 459-476 (author PDF at <https://ics.uci.edu/~chenli/pub/edbt04-alm.pdf>), Section 2 (author PDF pp. 4-5).
- F. Afrati, C. Li and P. Mitra, "Rewriting queries using views in the presence of arithmetic comparisons", *Theoretical Computer Science* 368(1-2), 2006, pp. 88-123, <https://doi.org/10.1016/j.tcs.2006.08.020> (author PDF at <https://ics.uci.edu/~chenli/pub/2006-alm.pdf>), Sections 2.1 and 2.2 (author PDF pp. 4-5).
