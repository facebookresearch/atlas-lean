# Translation of arrow-free bounded quantification into D<:

The source calculus $F_{<:}^{-}$ has types $\top$, variables $X$, and bounded universals $\forall X<:S.\,U$; there is no arrow constructor. For subtyping it uses the normal-form $F_{<:}$ rules without the arrow rule: every type is below $\top$; each variable is below itself; if $X<:T$ is bound in $\Gamma$ and $\Gamma\vdash T<:U$, then $\Gamma\vdash X<:U$. The universal rule is

$$
\frac{\Gamma\vdash S_2<:S_1\qquad \Gamma;X<:S_2\vdash U_1<:U_2}
     {\Gamma\vdash (\forall X<:S_1.\,U_1)<:(\forall X<:S_2.\,U_2)}.
$$

Fix distinct $D_{<:}$ variables $x_X$ corresponding to distinct source type variables $X$. With binders understood up to renaming, translate types by $E$ and contexts by $C$:

$$
\begin{aligned}
E(\top)&=\top, & E(X)&=x_X.A,\\
E(\forall X<:S.\,U)&=\forall(x_X:\{A:\bot..E(S)\})\,E(U),\\
C(\varnothing)&=\varnothing, & C(\Gamma;X<:T)&=C(\Gamma);x_X:\{A:\bot..E(T)\}.
\end{aligned}
$$

The empty context is denoted by $\varnothing$; semicolons extend contexts by one fresh binding.

## Depends on

- [Arrow-free bounded quantification in full F-sub](../../encoding-two-counter-machines-in-full-f-sub.md)
- [The calculus D<:](../the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, Figure 2, §4.2, Definition 7 (after Amin et al.), and §4.3, Definition 8 and the paragraph following Theorem 5, pp. 9:4, 9:6–7.
