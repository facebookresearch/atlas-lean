# Knuth–Bendix ordering

Let $\Sigma$ be a finite signature with set of function symbols $\Omega$, let $X$ be the set of variables, let $\succ$ be a strict partial ordering (the *precedence*) on $\Omega$, and let $w : \Omega \cup X \to \mathbb R_{\ge 0}$ be a *weight function* satisfying the *admissibility conditions*:

- $w(x) = w_0$ for every variable $x \in X$, for a fixed real $w_0 > 0$;
- $w(c) \ge w_0$ for every constant $c \in \Omega$;
- if $w(f) = 0$ for some unary $f \in \Omega$, then $f \succ g$ for every $g \in \Omega$ with $g \ne f$.

A binary or higher-arity symbol may have weight zero: besides nonnegativity there is no lower bound on its weight. The maximality condition concerns zero-weight **unary** symbols. Extend $w$ to terms by $w(f(t_1, \dots, t_n)) = w(f) + \sum_{i=1}^n w(t_i)$, and write $\#(x, t)$ for the number of occurrences of $x$ in $t$.

The *Knuth–Bendix ordering* $\succ_{\mathrm{kbo}}$ on $T_\Sigma(X)$ induced by $\succ$ and $w$ is defined by: $s \succ_{\mathrm{kbo}} t$ if and only if

1. $\#(x, s) \ge \#(x, t)$ for all variables $x$, and $w(s) > w(t)$, or
2. $\#(x, s) \ge \#(x, t)$ for all variables $x$, $w(s) = w(t)$, and
   - (a) $t = x$ and $s = f^n(x)$ for a variable $x$, a unary symbol $f$ and some $n \ge 1$, where $f^n(x)$ is $f$ applied $n$ times to $x$, or
   - (b) $s = f(s_1, \dots, s_m)$, $t = g(t_1, \dots, t_n)$ and $f \succ g$, or
   - (c) $s = f(s_1, \dots, s_m)$, $t = f(t_1, \dots, t_m)$ and $(s_1, \dots, s_m) \mathrel{(\succ_{\mathrm{kbo}})_{\mathrm{lex}}} (t_1, \dots, t_m)$, the $m$-fold lexicographic combination of $\succ_{\mathrm{kbo}}$.

The variable condition compares numbers of occurrences, not only sets of variables.

## Remarks

In the equal-root case, the first unequal argument determines the left-to-right comparison, so recursive comparisons use two proper subterms. The condition on the number of occurrences is essential. With distinct unary $f$ and binary $g$, the pair $f(x),g(x,x)$ fails that condition regardless of their weights. The analogous LPO variable-set condition would not forbid the pair.

## Depends on

- [Terms over a ranked signature](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Strict order associated with a partial order](../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None. This page defines the ordering.

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.5, p. 121, admissibility, recursive weight and cases (1), (2a)–(2c). Theorem 4.31, immediately following, is the separate simplification-ordering theorem.
