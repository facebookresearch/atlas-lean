# Syntax of finitary PCF with effect handlers

Fix an infinite supply of variable names and a separate set of operation names. The values $v$, computations $c$, and handlers $h$ of finitary PCF with effect handlers are the finite expressions generated mutually by

$$
\begin{aligned}
v &::= x \mid () \mid \mathtt{true} \mid \mathtt{false} \mid \lambda x.c \mid \mathtt{rec}\,x=v,\\
c &::= \mathtt{return}\,v \mid \mathit{op}\,v \mid v_1\,v_2 \mid \mathtt{if}\ v\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2 \mid \mathtt{let}\ x=c_1\ \mathtt{in}\ c_2 \mid \mathtt{with}\ h\ \mathtt{handle}\ c,\\
h &::= \{\mathtt{return}\,x=c,\ (\mathit{op}_i\,x_i\,k_i=c_i)_{i=1}^m\}.
\end{aligned}
$$

Here $()$ is the unit value, $\mathtt{true}$ and $\mathtt{false}$ are the Boolean values, $m\geq 0$, and the operation names in any one handler are pairwise distinct. A lambda binds its variable in its body, a recursive value binds its variable in the defining value, and a let binds its variable only in the second computation. Each clause binds its parameters only in its own body; in an operation clause $x_i$ is the argument and $k_i$ is the continuation, with $x_i\ne k_i$. Expressions are taken up to consistent renaming of bound variables. A program is a computation with no free variables. In the notation for computations, a bare value $v$ abbreviates $\mathtt{return}\,v$, an application $u\,v\,w$ of values abbreviates $\mathtt{let}\ a=u\,v\ \mathtt{in}\ a\,w$, and $c_1;c_2$ abbreviates $\mathtt{let}\ a=c_1\ \mathtt{in}\ c_2$, using a fresh $a$ in each case.

## Depends on

- [PCF variables](../var.md)

## Proof depends on

None.

## Sources

- Ryunosuke Endo and Tachio Terauchi, "Reachability is Decidable for ATM-Typable Finitary PCF with Effect Handlers", Programming Languages and Systems, Lecture Notes in Computer Science, Springer, 2025, doi:10.1007/978-981-95-3585-9_4, arXiv:2508.12572v2, Section 2, Figure 1 and the accompanying notation conventions.
