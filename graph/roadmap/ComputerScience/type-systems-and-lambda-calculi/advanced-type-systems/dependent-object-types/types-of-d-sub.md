# Types of D<:

The types $S, T, U$ of the calculus $D_{<:}$ are given by the grammar

$$
S, T, U ::= \top \mid \bot \mid \{A : S .. U\} \mid x.A \mid \forall(x : S)\, U_x,
$$

where $x$ ranges over variables and $A$ is one fixed label:

- $\top$ and $\bot$ are the top and bottom types;
- the type declaration $\{A : S .. U\}$ has the lower bound $S$ and the upper bound $U$, any two types;
- the path type $x.A$ selects the type member $A$ of the variable $x$;
- the dependent function type $\forall(x : S)\, U_x$ has a result type $U_x$ that may mention the argument $x$. It binds $x$ in $U_x$, not in $S$.

Variables are natural numbers, and types are taken up to renaming of bound variables. The definition covers the types under any number $n$ of binders: there a variable is a natural number or one of the $n$ bound variables, which are numbered from $0$ to $n - 1$, starting at the nearest binder. The types of the calculus are those with $n = 0$.

## Sources

- [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments* (§3, Fig. 3)](<https://arxiv.org/abs/1908.05294v1>).
