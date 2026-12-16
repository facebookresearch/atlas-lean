# Polynomial equations reduce to quadratic systems over the natural numbers

For every polynomial $p \in \mathbb{Z}[X_1, \dots, X_m]$ there are $r, k \ge 0$ and polynomials $q_1, \dots, q_r \in \mathbb{Z}[X_1, \dots, X_{m+k}]$ of degree at most $2$ such that, for every $x \in \mathbb{N}^m$, $p(x) = 0$ if and only if $q_1(x, y) = \dots = q_r(x, y) = 0$ for some $y \in \mathbb{N}^k$.

## Depends on

None.

## Proof depends on

None.

## Proof outline

The polynomials $q_i$ are obtained from $p$ by an explicit construction: one fresh variable for each multiplication in $p$, and quadratic equations assigning the fresh variables.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix B, paragraph "Capturing RE with two layers", printed p. 16.
