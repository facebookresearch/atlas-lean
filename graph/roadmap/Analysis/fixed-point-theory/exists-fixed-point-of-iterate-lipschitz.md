# Fixed points of maps whose iterates have null Lipschitz constants

Let $X$ be a nonempty
complete metric space, let $f : X \to X$, and write $f^n$ for the $n$-th iterate of $f$. Let
$(q_n)_{n \in \mathbb{N}}$ be a sequence of real numbers with $q_n \to 0$ such that
$d(f^n(x), f^n(y)) \le q_n \, d(x, y)$ for every $n \ge 1$ and all $x, y \in X$. Then $f$ has a
fixed point: there is $x \in X$ with $f(x) = x$.

The source's setting, with each $q_n$ nonnegative, is a special case: the sign of $q_n$ is not
needed, since $\max(q_n, 0)$ is also a Lipschitz bound for $f^n$.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Operator theory; Nonlinear operators and their properties), problem `ma_proofbench_l1_74`.
