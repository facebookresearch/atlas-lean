# Substitution for parallel βη-reduction

For untyped λ-terms $M,M',N,N'$ taken up to renaming of bound variables, let $\Rightarrow_{\beta\eta}$ be parallel βη-reduction and let $M[x:=N]$ denote capture-avoiding substitution of $N$ for free occurrences of $x$. For every variable $x$, if $M\Rightarrow_{\beta\eta} M'$ and $N\Rightarrow_{\beta\eta} N'$, then

$$
M[x:=N]\Rightarrow_{\beta\eta} M'[x:=N'].
$$

Induct on the derivation of $M\Rightarrow_{\beta\eta} M'$. The variable, abstraction, application and β-contraction rules use the usual capture-avoiding substitution clauses. In the η-rule, choose the bound variable $y$ distinct from $x$ and fresh for both substituends. If $M=\lambda y.(Ly)$ with $y$ not free in $L$, then $y$ is still not free in $L[x:=N]$. Apply the η-rule to the parallel step $L[x:=N]\Rightarrow_{\beta\eta} M'[x:=N']$ furnished by induction.

## Depends on

- [Parallel βη-reduction](parallel-beta-eta-reduction.md)

## Sources

- J.-L. Krivine, [*Lambda-Calculus, Types and Models*](https://www.irif.fr/~krivine/articles/Lambda.pdf), translated by R. Cori, author's online edition, Chapter 1, §4, Lemma 1.34 and its proof, p. 26.
