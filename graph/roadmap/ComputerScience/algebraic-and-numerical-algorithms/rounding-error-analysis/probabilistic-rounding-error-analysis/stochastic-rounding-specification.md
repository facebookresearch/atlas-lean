# Proportional stochastic rounding

For an input $x$ with greatest and least representable
neighbors, rounding selects the upper neighbor with probability
$(x - \mathrm{lower}) / (\mathrm{upper} - \mathrm{lower})$ and the lower neighbor with complementary
probability. Representable inputs round exactly, and the expectation is the input. For every natural
number $n$, `seeds n` is a probability measure on $\mathbb R^n$ under which the $n$ coordinates are
independent and each uniformly distributed on $[0, 1]$.

For binary precision $t \ge 1$, every endpoint $r$ satisfies $r = x (1 + \delta)$ with
$|\delta| \le 2 \cdot 2^{-t}$ for unbounded exponents, and within the normal range of a bounded
format. At half the smallest positive representable value (the smallest positive subnormal when
$t \ge 2$), both outcomes have relative error magnitude one (exceeding that bound when $t \ge 2$).
Equal-probability endpoint rounding is unbiased precisely at the midpoint of a nontrivial gap.
Neighbor existence is explicit for arbitrary sets; bounded formats have exponent bounds
$q_{\min} \le q_{\max}$, with last-place exponents as in `IsFloatIn`.

## Sources

- generalising M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic backward error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021), §1, (1.1)–(1.2) (proportional mode 2), and §2, (2.4a)–(2.4b), stated there for a binary floating-point system; the subnormal example and the midpoint criterion are not in the source, https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf.
