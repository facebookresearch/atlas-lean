# Diamond property of parallel βη-reduction

Let $\Rightarrow_{\beta\eta}$ be parallel βη-reduction on untyped λ-terms taken up to renaming of bound variables. If $T\Rightarrow_{\beta\eta} U$ and $T\Rightarrow_{\beta\eta} V$, there is a term $Z$ such that $U\Rightarrow_{\beta\eta} Z$ and $V\Rightarrow_{\beta\eta} Z$. Each branch joins in one parallel step, not just in an arbitrary sequence of ordinary βη-steps.

The proof inducts on the size of $T$, using the last rule in each step to separate congruence from contraction at the outermost constructor. Congruence on both branches reduces to smaller terms. Two outermost β-contractions join by the substitution lemma applied to the joins of their bodies and arguments. The same joins work if one branch retains the abstraction: contract its β-redex in the joining step. Two outermost η-contractions reduce the same function subterm and join by induction there. The mixed overlaps require two additional arguments:

- For $\lambda x.(Lx)$ with $x$ not free in $L$, one branch can contract the outermost η-redex and the other can contract a β-redex in $Lx$. In the latter case $L=\lambda y.B$; rename its binder to $x$. The abstraction on the β-branch is then a parallel reduct of $L$ by abstraction congruence. The η-branch also reduces from $L$, so the induction hypothesis on $L$ joins them. If the other branch instead preserves the application $Lx$, freshness of $x$ is preserved in the parallel reduct of $L$, and η-contraction joins after applying induction on $L$.
- For $(\lambda x.(Lx))N$ with $x$ not free in $L$, one branch can contract the outermost β-redex and the other can use η-contraction in function position. Both endpoints are parallel reducts of the smaller term $LN$. For the β endpoint use substitution on a parallel reduction of $Lx$, substituting $N$ on the left and its parallel reduct on the right. For the other endpoint use application congruence on the reductions of $L$ and $N$. Induction on $LN$ gives the required join.

## Depends on

- [Parallel βη-reduction](parallel-beta-eta-reduction.md)

## Proof depends on

- [Substitution for parallel βη-reduction](parallel-beta-eta-substitution.md)

## Sources

- J.-L. Krivine, [*Lambda-Calculus, Types and Models*](https://www.irif.fr/~krivine/articles/Lambda.pdf), translated by R. Cori, author's online edition, Chapter 1, §4, Lemmas 1.33–1.34 and the proof of Theorem 1.32, pp. 26–28. The mixed overlaps are cases b(ii) for an abstraction and b(ii) for an application, p. 27.
