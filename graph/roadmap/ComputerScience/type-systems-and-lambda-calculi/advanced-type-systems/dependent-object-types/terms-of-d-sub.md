# Terms of D<:

The terms $s, t, u$ of the calculus $D_{<:}$ are given by the grammar

$$
s, t, u ::= x \mid \{A = T\} \mid \lambda(x : T)\, t_x \mid x\ y \mid \mathtt{let}\ x = t\ \mathtt{in}\ u_x,
$$

where $x$ and $y$ range over variables and $T$ over [types](types-of-d-sub.md):

- the type tag $\{A = T\}$ gives the type member $A$ the type $T$;
- the abstraction $\lambda(x : T)\, t_x$ has a parameter $x$ of type $T$, which it binds in the body $t_x$;
- the application $x\ y$ applies a variable to a variable;
- $\mathtt{let}\ x = t\ \mathtt{in}\ u_x$ binds $x$ in $u_x$, not in $t$.

Variables are natural numbers, and terms are taken up to renaming of bound variables. As for types, the definition covers the terms under any number $n$ of binders, and the terms of the calculus are those with $n = 0$.

## Sources

- [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments* (§3, Fig. 3)](<https://arxiv.org/abs/1908.05294v1>).
