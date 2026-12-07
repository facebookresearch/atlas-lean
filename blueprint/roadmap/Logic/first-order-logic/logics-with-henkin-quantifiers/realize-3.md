# Satisfaction in $L_\sigma(\mathcal{Q})$

For a $\sigma$-structure $M$ and an assignment
$v$ of elements of $M$ to the variables in scope, `φ.Realize v` is the satisfaction relation
$M \models \varphi[v]$ of first-order logic with equality, with the clause for Henkin
quantifiers: for $Q$ with universal variables $x_1, \dots, x_{n_A}$ and existential variables
$y_1, \dots, y_{n_E}$, $M \models Q\,\varphi[v]$ iff there are functions $f_1, \dots, f_{n_E}$,
where $f_j$ is a function on $M$ of the universal variables $\bar{x}_j$ on which $y_j$ depends,
such that $M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(\bar{x}_1), \dots,
f_{n_E}(\bar{x}_{n_E}))[v]$.
