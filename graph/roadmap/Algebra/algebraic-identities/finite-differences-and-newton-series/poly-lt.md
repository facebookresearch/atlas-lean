# Integer-valued polynomial functions on a group

For a group $G$ and a natural number $d$,
this is the $\mathbb{Z}$-module of polynomial functions $g : G \to \mathbb{Z}$ of degree less than
$d$, a submodule of the module of all functions $G \to \mathbb{Z}$. It is defined by recursion on
$d$. Only the zero function has degree less than $0$. A function $g$ has degree less than $d + 1$
when, for every $h \in G$, its difference $w \mapsto g(wh) - g(w)$ has degree less than $d$. So $g$
has degree less than $d$ when all its $d$-fold differences vanish.

## Sources

- A. Leibman, *Polynomial mappings of groups*, Israel J. Math. 129 (2002), 29–60, for polynomial mappings between groups; the case of functions to the integers is formalized here.
