# Stochastic rounding

Let $F$ be a set of real numbers (in the source, the floating-point numbers) and $x$ a real number such that $F$ has a largest member $\lfloor x \rfloor$ at most $x$ and a smallest member $\lceil x \rceil$ at least $x$, the [neighbors](../neighbors.md) of $x$ in $F$. *Stochastic rounding* (in its proportional form) rounds $x$ to the random value with law

$$\mathrm{fl}(x) = \begin{cases} \lceil x \rceil & \text{with probability } p = (x - \lfloor x \rfloor)/(\lceil x \rceil - \lfloor x \rfloor), \\ \lfloor x \rfloor & \text{with probability } 1 - p, \end{cases}$$

when $\lfloor x \rfloor < \lceil x \rceil$ (the weight $p$ is the [upward probability](../probability-up.md)), and $\mathrm{fl}(x) = x$ with probability one otherwise, that is, when $\lfloor x \rfloor = \lceil x \rceil = x$, which happens exactly when $x \in F$.

## Remarks

The source's claims beyond the statement above. The source takes each elementary operation of a computation ($+$, $-$, $\times$, $/$ and the square root) to return its exact result rounded in this way (Section 2). For its binary floating-point format of precision $t$, with exponents between $e_{\min}$ and $e_{\max}$ ((2.1)), and $u = 2^{-t}$, the source states the bound $\mathrm{fl}(x) = x(1 + \delta)$ with $|\delta| \le 2u$, with no condition on $x$ ((2.4a)–(2.4b)). [One-step stochastic rounding in an unbounded binary format](../ae-exists-eq-mul-one-add.md) and [One-step stochastic rounding in the normal range](../ae-exists-eq-mul-one-add-of-normal.md) state this bound under conditions where it holds, and [Relative error at a subnormal midpoint](../exists-subnormal-midpoint-neighbors.md) shows that it fails below the normal range. The source also defines a mode that rounds to $\lceil x \rceil$ or $\lfloor x \rfloor$ with probability $1/2$ each ((1.1), mode 1), which [Stochastic rounding is unbiased](stochastic-rounding-is-unbiased.md) compares with this one.

## Related topics

- [Relative error at a subnormal midpoint](../exists-subnormal-midpoint-neighbors.md)

## Sources

- M. P. Connolly, N. J. Higham and T. Mary, "Stochastic rounding and its probabilistic backward error analysis", *SIAM J. Sci. Comput.* 43(1):A566–A585, 2021; MIMS EPrint 2020.12, Section 1, definitions (1.1) (mode 1) and (1.2) (mode 2, the form used here), and Section 2, the format (2.1) and the bounds (2.4a)–(2.4b). <https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf>
