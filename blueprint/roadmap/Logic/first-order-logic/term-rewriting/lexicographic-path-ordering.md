# Lexicographic path ordering

Let $\Sigma$ be a finite signature with set of function symbols $\Omega$, let $X$ be the countably infinite set of variables, and let $\succ$ be a strict partial ordering (a transitive and irreflexive relation) on $\Omega$, the *precedence*. The *lexicographic path ordering* $\succ_{\mathrm{lpo}}$ on $T_\Sigma(X)$ induced by $\succ$ is defined by: $s \succ_{\mathrm{lpo}} t$ if and only if

1. $t \in \mathrm{var}(s)$ and $t \ne s$, or
2. $s = f(s_1, \dots, s_m)$, $t = g(t_1, \dots, t_n)$, and
   - (a) $s_i \succeq_{\mathrm{lpo}} t$ for some $i$, or
   - (b) $f \succ g$ and $s \succ_{\mathrm{lpo}} t_j$ for all $j$, or
   - (c) $f = g$, $s \succ_{\mathrm{lpo}} t_j$ for all $j$, and $(s_1, \dots, s_m) \mathrel{(\succ_{\mathrm{lpo}})_{\mathrm{lex}}} (t_1, \dots, t_n)$.

Here $\succeq_{\mathrm{lpo}}$ is equality or strict LPO, and $(\succ_{\mathrm{lpo}})_{\mathrm{lex}}$ is the $m$-fold lexicographic combination of $\succ_{\mathrm{lpo}}$, comparing argument lists from left to right: $(s_1, \dots, s_m) \mathrel{(\succ_{\mathrm{lpo}})_{\mathrm{lex}}} (t_1, \dots, t_m)$ if, for some $k$, $s_i = t_i$ for all $i < k$ and $s_k \succ_{\mathrm{lpo}} t_k$. In clause 2(c), $f = g$ forces $m = n$. In clause 1, $t$ is a variable that occurs in $s$; how often it occurs is not part of the condition.

## Remarks

This definition compares argument lists from left to right, not as multisets. In clause 2(a) the recursive comparison uses a proper child on the left; in 2(b) it uses a proper child on the right; in 2(c) it compares the whole left term to right children and compares pairs of children lexicographically. Each such call decreases the sum of the numbers of nodes of the two terms. This explains the recursion without assuming that LPO is already known to be well-founded.

## Depends on

- [Terms over a ranked signature](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Strict order associated with a partial order](../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None. This page defines the ordering.

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.5, p. 119 (the defining clauses), and p. 120 (comparison of argument lists and other statuses); §3.1, pp. 45–48 (variables and terms). The simplification-order theorem is a separate result, Theorem 4.29.
