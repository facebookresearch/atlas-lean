# Goldberg–Jerrum VC bounds for classes parameterized by real numbers

Goldberg and Jerrum bounded the VC dimension of concept classes whose membership is decided by a single real-arithmetic program with real parameters, linearly in the number of parameters times the running time.

**Theorem (Goldberg–Jerrum, 1995).** Let $k, n, t \ge 1$ and let $\Pi$ be a single program in the real-arithmetic model that takes as input a parameter vector $w \in \mathbb{R}^k$ and a point $x \in \mathbb{R}^n$, performs at most $t$ operations on every input, each operation being one of $+, -, \times, /$ on real numbers (division only by a value that is nonzero on that branch) or a conditional jump on a comparison $>$, $\ge$ or $=$ between real numbers, and halts with output $0$ or $1$. For $w \in \mathbb{R}^k$ let $C_w = \{x \in \mathbb{R}^n : \Pi(w, x) = 1\}$ and $\mathcal{C} = \{C_w : w \in \mathbb{R}^k\}$. Then $\mathrm{VC}(\mathcal{C}) = O(k t)$. In the second, formula version: if for each $x$ the set $\{w : x \in C_w\}$ is defined by a Boolean combination of at most $s$ atomic predicates of the form $p(w, x) > 0$ or $p(w, x) = 0$, each $p$ a polynomial in $w$ of degree at most $d$ (for fixed $x$), then $\mathrm{VC}(\mathcal{C}) \le 2k\log_2(8eds)$.

## Expansion

For the formula version, fix $m$ points $x_1, \ldots, x_m$. The labeling realized by $w$ is determined by the sign vector of the $ms$ polynomials $p(w, x_j)$ in $w$. By Warren's theorem (in the version that counts sign conditions including zeros), $ms$ polynomials of degree at most $d$ in $k$ variables realize at most $(8edms/k)^k$ sign vectors; requiring all $2^m$ labelings yields $m \le 2k\log_2(8eds)$. For programs, unroll the computation along each branch: on a branch, every intermediate value is a rational function of $w$ of degree at most $2^t$, and the branch is determined by at most $t$ comparisons; a finer counting that tracks degrees along the branch (or that introduces a new variable per division) gives the linear bound $O(kt)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Warren's bound on the number of sign vectors (including zero) of a family of real polynomials.
- Unrolling a real-arithmetic program into branches defined by polynomial sign conditions.
- Bounding VC dimension via the number of realizable labelings.

## Depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)

## Proof depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)

## Sources

- P. W. Goldberg and M. R. Jerrum, "Bounding the Vapnik-Chervonenkis dimension of concept classes parameterized by real numbers", Machine Learning 18(2–3) (1995), 131–148, [doi:10.1007/BF00993408](https://doi.org/10.1007/BF00993408) (main theorems for programs and for Boolean formulas over polynomial sign conditions).
