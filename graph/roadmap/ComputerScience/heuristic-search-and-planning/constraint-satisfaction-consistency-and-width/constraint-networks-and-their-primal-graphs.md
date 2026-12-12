# Constraint networks and their primal graphs

A *constraint network* consists of variables $X_1, \dots, X_n$, finite domains $D_1, \dots, D_n$ and finitely many constraints. A *constraint* is a pair $(R, S)$, also written $R_S$, of a set $S \subseteq \{X_1, \dots, X_n\}$ of variables, its *scope*, and a *relation* $R$ on $S$: a set of assignments of a value of $D_i$ to each variable $X_i \in S$, given extensionally as a table of the allowed tuples. Constraints may have any arity $|S|$.

- A *solution* is an assignment of a value of $D_i$ to every variable $X_i$ that satisfies every constraint: for each constraint $(R, S)$, its restriction to $S$ is a tuple of $R$. The network is *consistent* if it has a solution.
- The *primal graph*, also called the *constraint graph*, has the variables as vertices and an edge between two distinct variables exactly when they appear together in the scope of some constraint.

## Sources

- R. Dechter, "Bucket elimination: a unifying framework for reasoning", *Artificial Intelligence* 113 (1999) 41–85, doi:[10.1016/S0004-3702(99)00059-4](https://doi.org/10.1016/S0004-3702(99)00059-4), author copy <http://ics.uci.edu/~dechter/publications/r76A.pdf>, Section 2 (pp. 45–46): "A Constraint Network consists of a set of Variables X = {X1, …, Xn}, Domains D = {D1, …, Dn}, Di = {v1, …, vk} and Constraints RS1, …, RSt, where Si ⊆ X"; "A constraint is a pair (R, S) where S is a subset of the variables S = {X1, …, Xr}, also called its scope and R is a relation defined over S, namely, R ⊆ D1 × D2 × ⋯ × Dr, whose tuples denote the legal combination of values."; "A constraint graph associates each variable with a node and connects any two nodes whose variables appear in the same scope. A solution is an assignment of a value to each variable that does not violate any constraint. Constraints can be expressed extensionally using relations or intentionally by a mathematical formula or a procedure."
