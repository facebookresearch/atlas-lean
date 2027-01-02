# The calculus D<:

$D_{<:}$ is the fragment of dependent object types with type declarations $\{A : S .. U\}$ bounded below and above, path types $x.A$ selecting the single type label $A$ of a variable, and dependent function types; its typing and subtyping rules are mutually recursive.

**Syntax.** [Types](types-of-d-sub.md), [values](values-of-d-sub.md) and [terms](terms-of-d-sub.md) are

$$
S, T, U ::= \top \mid \bot \mid \{A : S .. U\} \mid x.A \mid \forall(x : S)\, U_x, \qquad v ::= \{A = T\} \mid \lambda(x : T)\, t_x, \qquad s, t, u ::= x \mid v \mid x\ y \mid \mathtt{let}\ x = t\ \mathtt{in}\ u_x,
$$

with variables $x, y, z$; [contexts](contexts-of-d-sub.md) $\Gamma$ list typings $x : S$. A subscript marks a variable that may occur, and $U_y$ is $U_x$ with $y$ in place of $x$.

**Type assignment.** The judgment $\Gamma \vdash t : T$, that the term $t$ has the type $T$ in the context $\Gamma$, is defined together with [subtyping](subtyping-in-d-sub.md) $\Gamma \vdash S <: U$. The two judgments are the least relations closed under the rules of subtyping and the following rules.

- Var: $\Gamma \vdash x : \Gamma(x)$ for every variable $x$ that $\Gamma$ types, where $\Gamma(x)$ is the type in its most recent typing.
- Sub: if $\Gamma \vdash t : S$ and $\Gamma \vdash S <: U$, then $\Gamma \vdash t : U$.
- All-I: if $\Gamma; x : S \vdash t_x : U_x$ for all but finitely many variables $x$, then $\Gamma \vdash \lambda(x : S)\, t_x : \forall(x : S)\, U_x$.
- All-E: if $\Gamma \vdash x : \forall(z : S)\, U_z$ and $\Gamma \vdash y : S$, then $\Gamma \vdash x\ y : U_y$.
- Typ-I: $\Gamma \vdash \{A = T\} : \{A : T .. T\}$.
- Let: if $\Gamma \vdash t : S$ and $\Gamma; x : S \vdash u_x : U$ for every variable $x$ outside some finite set that contains the free variables of $U$, then $\Gamma \vdash \mathtt{let}\ x = t\ \mathtt{in}\ u_x : U$.

The variables that a rule leaves out can be those of $\Gamma$ and of the terms and types at hand, so $x$ can always be taken fresh. No rule asks that $\Gamma$ or a type be well formed.

The subtyping problem asks, given $\Gamma$, $S$ and $U$, whether $\Gamma \vdash S <: U$ is derivable; the typing problem asks, given $\Gamma$, $t$ and $T$, whether $\Gamma \vdash t : T$ is derivable.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read as arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>: the definition of $D_{<:}$ (the figure "Definition of $D_{<:}$" and the definition that follows it), in the section "Definitions of $F_{<:}$ and $D_{<:}$" of that version, after Amin, Grütter, Odersky, Rompf and Stucki.
