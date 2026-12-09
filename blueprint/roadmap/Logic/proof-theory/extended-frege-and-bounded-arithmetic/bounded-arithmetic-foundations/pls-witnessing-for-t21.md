# Buss–Krajíček PLS witnessing theorem for T^1_2

The $\Sigma^b_1$-definable total search problems (and functions) of Buss's theory $T^1_2$ are precisely those definable as projections of Polynomial Local Search ($\mathrm{PLS}$) problems, separating $T^1_2(\alpha)$ from $S^1_2(\alpha)$ in the relativized setting.

A *Polynomial Local Search* ($\mathrm{PLS}$) problem is specified by polynomial-time computable functions $(F, s_0, c, N)$ where for each instance $x$, $F(x)$ is a polynomial-time decidable nonempty finite set of feasible solutions of bit-length at most $p(|x|)$ containing a designated initial solution $s_0(x) \in F(x)$, $c(x, s) \in \mathbb{N}$ is an integer cost bounded by $2^{p(|x|)}$, and $N(x, s) \in F(x)$ returns a neighbor satisfying either $N(x, s) = s$ (a local optimum) or $c(x, N(x, s)) < c(x, s)$.

**Theorem (Buss–Krajíček).**

1. *Witnessing for $T^1_2$:* Let $\varphi(x, y)$ be a $\Sigma^b_1$-formula such that $T^1_2 \vdash \forall x\, \exists y\, \varphi(x, y)$. Then there exist a $\mathrm{PLS}$ problem $(F, s_0, c, N)$ and a polynomial-time projection function $g$ such that for every input $x$ and every local optimum $s \in F(x)$ (with $N(x, s) = s$), $\mathbb{N} \models \varphi(x, g(x, s))$. Conversely, every $\mathrm{PLS}$ problem is provably total in $T^1_2$ via $\Sigma^b_1$-minimization (equivalent to $\Sigma^b_1$-IND over $\mathrm{BASIC}$).
2. *Relativized separation:* For a fresh unary predicate symbol $\alpha$, $T^1_2(\alpha)$ is not $\forall \Sigma^b_1(\alpha)$-conservative over $S^1_2(\alpha)$ (and more generally $T^i_2(\alpha)$ is not $\forall \Sigma^b_i(\alpha)$-conservative over $S^i_2(\alpha)$ for $i \ge 1$).

**Proof sketch.** To prove totality of a $\mathrm{PLS}$ problem in $T^1_2$, apply $\Sigma^b_1$-minimization (derived directly from $\Sigma^b_1$-IND) to the $\Sigma^b_1$-definable nonempty set of achievable costs $\{k \le c(x, s_0(x)) : \exists s \in F(x)\, (c(x, s) = k)\}$: the minimum achievable cost $k^*$ is realized by some feasible solution $s^* \in F(x)$, which cannot admit a strictly cheaper neighbor $N(x, s^*)$ and is therefore a local optimum. Conversely, given a free-cut-free $T^1_2$-proof of $\forall x\, \exists y\, \varphi(x, y)$, structural induction on the sequent derivation composes $\mathrm{PLS}$ problems for each rule, with each $\Sigma^b_1$-IND inference realized by iterating a $\mathrm{PLS}$ improvement step.

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)

## Sources

- S. R. Buss and J. Krajíček, "An application of Boolean complexity to separation problems in bounded arithmetic", *Proceedings of the London Mathematical Society* (3) 69(1):1–21, 1994, [doi:10.1112/plms/s3-69.1.1](https://doi.org/10.1112/plms/s3-69.1.1) (Theorems 3 and 5: $\Sigma^b_1$-definable functions of $T^1_2$ are projections of $\mathrm{PLS}$ problems; relativized separation of $T^i_2(\alpha)$ from $S^i_2(\alpha)$).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VIII, Section VIII.5: $TV^1$ and Polynomial Local Search).
