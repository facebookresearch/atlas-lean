# Constraint networks and their primal graphs

A *constraint network* consists of variables $X_1, \dots, X_n$, finite nonempty domains $D_1, \dots, D_n$, as in the source's $D_i = \{v_1, \dots, v_k\}$, and finitely many constraints. A *constraint* is a pair $(R, S)$, also written $R_S$, of a set $S \subseteq \{X_1, \dots, X_n\}$ of variables, its *scope*, and a *relation* $R$ on $S$: a set of assignments of a value of $D_i$ to each variable $X_i \in S$, given extensionally as a table of the allowed tuples. Constraints may have any arity $|S|$.

- A *solution* is an assignment of a value of $D_i$ to every variable $X_i$ that satisfies every constraint: for each constraint $(R, S)$, its restriction to $S$ is a tuple of $R$. The network is *consistent* if it has a solution.
- The *primal graph*, also called the *constraint graph*, has the variables as vertices and an edge between two distinct variables exactly when they appear together in the scope of some constraint.

## Sources

- R. Dechter, "Bucket elimination: a unifying framework for reasoning", *Artificial Intelligence* 113 (1999) 41–85, doi:[10.1016/S0004-3702(99)00059-4](https://doi.org/10.1016/S0004-3702(99)00059-4), author copy <http://ics.uci.edu/~dechter/publications/r76A.pdf>, §2, Fig. 3, Theorems 1–2, pp. 45–48.
