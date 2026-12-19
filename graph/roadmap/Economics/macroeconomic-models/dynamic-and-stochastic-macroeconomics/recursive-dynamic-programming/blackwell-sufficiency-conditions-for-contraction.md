# Blackwell's sufficient conditions for a contraction

An operator on bounded real functions that preserves pointwise order and discounts additive nonnegative constants by a factor $\beta \in (0, 1)$ is a $\beta$-contraction in the supremum norm.

Let $X \subseteq \mathbb{R}^\ell$ be nonempty, let $B(X)$ be the normed space of bounded functions $f : X \to \mathbb{R}$ with supremum norm $\|f\|_\infty = \sup_{x \in X} |f(x)|$, and let $T : B(X) \to B(X)$ satisfy two conditions:

1. **Monotonicity:** for all $f, g \in B(X)$, if $f(x) \le g(x)$ for every $x \in X$, then $(Tf)(x) \le (Tg)(x)$ for every $x \in X$.
2. **Discounting:** there exists $\beta \in (0, 1)$ such that for every $f \in B(X)$, every scalar $a \ge 0$, and every $x \in X$,

    $$
    \bigl(T(f + a)\bigr)(x) \le (Tf)(x) + \beta a,
    $$

    where $(f + a)(x) = f(x) + a$.

**Theorem (Stokey–Lucas–Prescott Theorem 3.3).** Under conditions (1) and (2), $T$ is a contraction of modulus $\beta$ on $(B(X), \|\cdot\|_\infty)$: for all $f, g \in B(X)$,

$$
\|Tf - Tg\|_\infty \le \beta \|f - g\|_\infty.
$$

**Proof sketch.** For any $f, g \in B(X)$, write $f \le g + \|f - g\|_\infty$ pointwise. Monotonicity and discounting with $a = \|f - g\|_\infty \ge 0$ give $Tf \le T(g + a) \le Tg + \beta a$, hence $Tf - Tg \le \beta \|f - g\|_\infty$. Exchanging $f$ and $g$ yields $|(Tf)(x) - (Tg)(x)| \le \beta \|f - g\|_\infty$ for all $x \in X$, and taking the supremum over $x$ gives the contraction bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 3.2, Theorem 3.3 (p. 54).
- David Blackwell, "Discounted Dynamic Programming", *The Annals of Mathematical Statistics* 36(1):226–235, 1965, [doi:10.1214/aoms/1177700285](https://doi.org/10.1214/aoms/1177700285), Theorem 5 (p. 232, equality-discounting precursor).
