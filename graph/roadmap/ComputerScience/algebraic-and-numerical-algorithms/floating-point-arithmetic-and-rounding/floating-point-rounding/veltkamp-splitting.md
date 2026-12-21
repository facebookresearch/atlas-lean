# Veltkamp splitting of a floating-point number

Let $K$ be a linearly ordered field with a floor function. For a natural number $q$, a [binary floating-point number](is-float.md) of precision $q$ is a value $m 2^e$ in $K$ with integers $m,e$ and $|m| < 2^q$. The exponent is unbounded.

Let $p \ge 3$ and $s$ be integers with $p/2 \le s \le p - 1$, where the lower bound means $p \le 2s$. Let $a \in K$ be a floating-point number of precision $p$, possibly zero. Write $\mathrm{fl}$ for [rounding to nearest with ties to even](fl.md) at precision $p$. The [Veltkamp splitting algorithm](veltkamp-split.md) computes

$$\begin{aligned}
c &= \mathrm{fl}\bigl((2^s + 1)\,a\bigr), & a_{\mathrm{big}} &= \mathrm{fl}(c - a), \\
a_{\mathrm{hi}} &= \mathrm{fl}(c - a_{\mathrm{big}}), & a_{\mathrm{lo}} &= \mathrm{fl}(a - a_{\mathrm{hi}}).
\end{aligned}$$

Then

$$a = a_{\mathrm{hi}} + a_{\mathrm{lo}}, \qquad |a_{\mathrm{lo}}| \le |a_{\mathrm{hi}}|,$$

and $a_{\mathrm{hi}}$ and $a_{\mathrm{lo}}$ are representable with at most $p-s$ and $s-1$ significand bits, respectively. The two parts are [nonoverlapping](nonoverlapping.md): for some integers $r,t$, one part equals $r2^t$ and the other has absolute value strictly less than $2^t$. Zero overlaps no number, and the split of zero is $(0,0)$.

For comparison, two floating-point numbers $x,y$ are [nonadjacent](floating-point-expansions/nonoverlapping-expansion.md) if each of the pairs $(x,y)$, $(2x,y)$ and $(x,2y)$ is nonoverlapping.

## Informally uses

- [Sterbenz's lemma](is-float-sub.md)
- [The relative error bound](abs-fl-sub-le.md)

## Sources

- J. R. Shewchuk, [*Adaptive precision floating-point arithmetic and fast robust geometric predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf), *Discrete & Computational Geometry* 18(3):305–363, 1997; technical report version CMU-CS-96-140R, Section 2.1 and Section 2.5, algorithm SPLIT and Theorem 17 (credited to Dekker) (not read; unverified).
