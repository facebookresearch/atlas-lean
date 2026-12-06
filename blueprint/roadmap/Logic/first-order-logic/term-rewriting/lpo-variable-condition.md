# Variable condition for the lexicographic path ordering

Let $\succ_{\mathrm{lpo}}$ be the [lexicographic path ordering](lexicographic-path-ordering.md) on $T_\Sigma(X)$ induced by a precedence $\succ$. For all $s, t \in T_\Sigma(X)$, if $s \succ_{\mathrm{lpo}} t$, then $\mathrm{var}(s) \supseteq \mathrm{var}(t)$.

## Proof sketch

Proceed by strong induction on the total number of nodes $|s|+|t|$, splitting on the clause that gives $s \succ_{\mathrm{lpo}} t$:

- Clause 1: $t$ is a variable in $\mathrm{var}(s)$, so $\mathrm{var}(t) = \{t\} \subseteq \mathrm{var}(s)$.
- Clause 2(a): $s = f(s_1, \dots, s_m)$ and $s_i \succeq_{\mathrm{lpo}} t$. If $s_i = t$, then $\mathrm{var}(t) = \mathrm{var}(s_i) \subseteq \mathrm{var}(s)$. Otherwise $s_i \succ_{\mathrm{lpo}} t$ with $|s_i| + |t| < |s| + |t|$, and the induction hypothesis gives $\mathrm{var}(t) \subseteq \mathrm{var}(s_i) \subseteq \mathrm{var}(s)$.
- Clauses 2(b) and 2(c): $t = g(t_1, \dots, t_n)$ and $s \succ_{\mathrm{lpo}} t_j$ for every $j$, with $|s| + |t_j| < |s| + |t|$. By the induction hypothesis, $\mathrm{var}(t) = \bigcup_j \mathrm{var}(t_j) \subseteq \mathrm{var}(s)$ (the empty union when $n = 0$).

The lexicographic comparison in 2(c) is not needed for this conclusion.

## Remarks

Inclusion concerns sets of variables, not their multiplicities. With $f\succ g$, the LPO clauses allow $f(x)\succ_{\mathrm{lpo}} g(x,x)$ because $f(x)$ dominates each occurrence of $x$.

## Depends on

- [Lexicographic path ordering](lexicographic-path-ordering.md)

## Proof depends on

- [Well-founded induction, here on the sum of the two term sizes](../../../Order/ordered-sets/well-founded-induction.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.5, Lemma 4.28, p. 119, and the induction on the sum of term sizes; §3.1, pp. 45–47, the term grammar and variable sets.
