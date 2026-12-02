# The second-best procedure needs ⌈log₂ N⌉ rationales

Let $X$ be a finite set with $N \ge 2$ elements and $\succ$ a strict linear order on $X$. A choice function $c$ on the nonempty subsets of $X$ *follows the second-best procedure* for $\succ$ when $c(A)$ is the second-greatest element of $A$ under $\succ$ for every $A$ with at least two elements (on a singleton a choice function has no freedom: $c(\{x\}) = x$). Its [rationalization number](rationalization-by-multiple-rationales.md) equals $\lceil \log_2 N \rceil$.

The upper bound is an induction on $N = 2^n$, splitting $X$ into its $2^{n-1}$ best and $2^{n-1}$ worst elements, combining $(n-1)$-order RMRs of the two halves into $n - 1$ orders and adding one more order. For general $N$, embed $(X, \succ)$ in a strictly linearly ordered set of $2^{\lceil \log_2 N \rceil}$ elements; the second-best procedure there restricts to the one on $X$, and so does any of its RMRs. The source proves the matching lower bound in the same section.

## Depends on

- [Rationalization by multiple rationales](rationalization-by-multiple-rationales.md)

## Proof depends on

None beyond the statement prerequisites: the source proof uses the definition of the rationalization number, induction on $n$, and restriction of orders to a subset, as described above.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 3.1, definition of the second-best procedure, Proposition 3 ("$r(c) = \log_2 N$, rounded off to the higher integer") and its proof. The source's procedure is stated for every $A \subseteq X$; second-best elements exist only for menus with at least two elements, and Section 1 defines a choice function as assigning to each nonempty set one of its elements.
