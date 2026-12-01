# Every choice function has a rationalization by N − 1 orders

Let $X$ be a finite set with $N \ge 2$ elements. For every choice function $c$ on the nonempty subsets of $X$, the [rationalization number](rationalization-by-multiple-rationales.md) satisfies $r(c) \le N - 1$.

Proof. Let $b \ne c(X)$. For each $a \ne b$ take a strict linear order $\succ_a$ with $a$ first and $b$ second. If $c(A) = a \ne b$, then $\succ_a$ rationalizes the choice. If $c(A) = b$, then $A \ne X$, so some $x \notin A$; in $\succ_x$ the only element above $b$ is $x$, which is not in $A$, so $b$ is the $\succ_x$-greatest element of $A$. These are $N - 1$ orders.

## Depends on

- [Rationalization by multiple rationales](rationalization-by-multiple-rationales.md)

## Proof depends on

None beyond the statement prerequisites: the proof above uses only the definition of a rationalization by multiple rationales.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 2, Proposition 1 and its proof. The source states the bound for every choice function; it fails for $N = 1$, where $r(c) = 1$, so the page assumes $N \ge 2$ (the source's proof begins by choosing $b \ne c(X)$).
