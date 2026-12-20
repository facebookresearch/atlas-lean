# The standard model for rounding

Let $K$ be a linearly ordered field
with a floor function and let $p$ be a natural number. For every $x \in K$,
$\mathrm{fl}(x)$ can be written as $\mathrm{fl}(x) = x(1 + \delta)$ with
$|\delta| \le 2^{-p}$. For $p \ge 1$, this is the standard model for rounding
$x$ to nearest, ties to even, with $p$-bit significands.

The exponent is unbounded, so this holds for every $x$, with no underflow or
overflow.
