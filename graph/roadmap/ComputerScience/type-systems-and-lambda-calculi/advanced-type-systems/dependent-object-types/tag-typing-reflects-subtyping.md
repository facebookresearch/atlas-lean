# Tag typing in D<: reflects arrow-free F-sub subtyping

Let $F_{<:}^{-}$ be full $F_{<:}$ without arrows. Its types are variables,
$\top$ and bounded universals. Use the normal-form subtyping rules: every
type is below $\top$, each variable is below itself, and $X <: U$ follows
from $X <: T$ in the context and a derivation of $T <: U$ there. To compare
$\forall X <: S_1.\,U_1$ with $\forall X <: S_2.\,U_2$, the premises are
$S_2 <: S_1$ and, under the additional binding $X <: S_2$, $U_1 <: U_2$.

Take a finite context $\Gamma$ of distinct variables, each upper bound
referring only to earlier bindings, and types $S,U$ whose free variables occur in
$\Gamma$. The empty context is allowed. Identify expressions up to renaming
bound variables.

Write $E$ and $C$ for the type and context translations into $D_{<:}$.
Each $X$ has a distinct corresponding variable $x_X$. Put $E(\top)=\top$,
$E(X)=x_X.A$ and

$$
E(\forall X <: T.\,V)=\forall(x_X : \{A : \bot .. E(T)\})\,E(V).
$$

In $C(\Gamma)$, replace each binding $X <: T$ in order by
$x_X : \{A : \bot .. E(T)\}$.

If the tag for $E(S)$ admits the following declaration type, then the
original subtyping judgement holds:

$$
C(\Gamma) \vdash_{D_{<:}} \{A = E(S)\} : \{A : \bot .. E(U)\}
\quad\Longrightarrow\quad
\Gamma \vdash_{F_{<:}^{-}} S <: U.
$$

## Depends on

- [Encoding two-counter machines in full F-sub subtyping](../encoding-two-counter-machines-in-full-f-sub.md) for the arrow-free syntax and full quantifier rule.
- [The calculus D<:](the-calculus-d-sub.md)

## Proof depends on

- [Subtyping in D<: is undecidable](subtyping-in-d-sub-is-undecidable.md) for the intermediate results in its reduction: invertibility of translated contexts, inversion for declarations and reflection of translated subtyping.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, [*Undecidability of $D_{<:}$ and Its Decidable Fragments*](https://plg.uwaterloo.ca/~olhotak/pubs/popl20.pdf), *PACMPL* 4 (POPL), article 9 (2020), author-hosted published version: §2, Definitions 1–2 (scope); §3, Figures 2–3 and §4.3, Definition 8 (rules); §4.2, Definition 7 and §4.3 (translation); §4.7, Theorem 15 and its proof, p. 9:13 (implication, using Lemmas 6 and 9(1) and Theorem 12).
- Hu and Lhoták, [same work, arXiv:1908.05294v1](https://arxiv.org/abs/1908.05294v1) (2019), §4.7, Theorem 15, p. 1:13 (same implication).
