# The calculus F<: without function types

$F_{<:}^-$ is the subtyping fragment of system $F_{<:}$ that keeps only the top type, type variables and bounded universal types, presented by the normal-form subtyping rules, in which transitivity is not a rule.

**Definition.** The types of $F_{<:}^-$ are given by

$$
S, T, U ::= \top \mid X \mid \forall X <: S.\, U,
$$

with type variables $X$, where $\forall X <: S.\, U$ binds $X$ in $U$ and types are identified up to renaming of bound variables. A context $\Gamma$ is a list of bounds $X <: T$. The subtyping judgment $\Gamma \vdash_{F^-} S <: U$ is derived by four rules:

- F-Top: $\Gamma \vdash_{F^-} T <: \top$;
- F-VarRefl: $\Gamma \vdash_{F^-} X <: X$;
- F-Tvar': from $X <: T \in \Gamma$ and $\Gamma \vdash_{F^-} T <: U$, infer $\Gamma \vdash_{F^-} X <: U$;
- F-All: from $\Gamma \vdash_{F^-} S' <: S$ and $\Gamma;\, X <: S' \vdash_{F^-} U <: U'$, infer $\Gamma \vdash_{F^-} \forall X <: S.\, U <: \forall X <: S'.\, U'$.

As in the source, contexts are well formed (each variable is declared at most once, with a bound whose free variables are declared before it) and types are closed with respect to their context. The *subtyping problem* of $F_{<:}^-$ asks, given $\Gamma$, $S$ and $U$, whether $\Gamma \vdash_{F^-} S <: U$ is derivable.

These are the normal-form rules of $F_{<:}$ with function types and their rule removed.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 2, Definitions 1 and 2, p. 1:3 (closed types, well-formed contexts); Section 3, Figure 2 and Definition 4, p. 1:4 (the normal form of $F_{<:}$); Section 4.3, Definition 8, p. 1:7.
