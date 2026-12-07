# Hypothesis-removal barrier: dropping $|\alpha| < 1$ and Hardy–Littlewood prime pairs

Dropping the support restriction $|\alpha| < 1$ pushes Montgomery's prime-side Dirichlet polynomial of length $X = T^{|\alpha|} > T$ past the diagonal range; assuming RH together with uniform Hardy–Littlewood prime-pair asymptotics yields $F(\alpha, T) = 1 + o(1)$ for $1 \le |\alpha| < 2$.

Assume the Riemann hypothesis and the following uniform quantitative Hardy–Littlewood prime-pair hypothesis: for every $\varepsilon > 0$ and every $x \ge 2$, uniformly for even integers $h = 2k$ with $1 \le h \le x^{1/2}$,

$$
\sum_{n \le x} \Lambda(n)\Lambda(n + h) = \mathfrak{S}(h)\,x + O_\varepsilon\!\left(x^{1/2 + \varepsilon}\right),
\qquad
\mathfrak{S}(h) := 2 C_2 \prod_{\substack{p \mid h \\ p > 2}} \frac{p - 1}{p - 2},
$$

where $C_2 = \prod_{p > 2}\bigl(1 - (p - 1)^{-2}\bigr)$ is the twin-prime constant (the singular series of the Hardy–Littlewood $2$-tuple $(0, h)$). Then for every fixed $\delta \in (0, 1)$, uniformly for $1 \le |\alpha| \le 2 - \delta$,

$$
F(\alpha, T) = 1 + o(1) \qquad (T \to \infty).
$$

## Remarks

In Montgomery's explicit-formula representation, for $|\alpha| < 1$ the prime sum has length $X = T^{|\alpha|} = o(T)$, so diagonal terms dominate and produce $F(\alpha, T) \sim |\alpha|$. Once $|\alpha| \ge 1$, the length $X = T^{|\alpha|}$ exceeds $T$ and off-diagonal prime-pair correlations $\sum_{n \le X} \Lambda(n)\Lambda(n + h)$ enter at leading order $T \log T$; Montgomery (1973, Section 3) and Bogomolny–Keating (1996) heuristically relate the flattening $F(\alpha, T) \sim 1$ across $|\alpha| \ge 1$ to the Hardy–Littlewood prime-pair asymptotic.

## Depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [The Hardy–Littlewood singular series](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-singular-series.md)
- [Hardy–Littlewood prime-tuple conjecture](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md)

## Proof depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](../pair-correlation-and-zero-statistics/montgomery-pair-correlation-theorem.md)
- [Weil explicit formula for the zeta zero configuration](../../zeros-of-the-riemann-zeta-function/weil-explicit-formula-for-zeta.md)
- [The Hardy–Littlewood singular series](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-singular-series.md)
- [Hardy–Littlewood prime-tuple conjecture](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md)

## Expansion

Break the proof into: (1) applying Goldston–Gonek's mean-value theorem for long Dirichlet polynomials ($N = T^\alpha > T$) to the prime sum $\sum_{n \le N} \Lambda(n) n^{-1/2 - it}$ arising from Montgomery's explicit formula, expressing the off-diagonal contribution in terms of weighted averages of $\sum_{n \le x} \Lambda(n)\Lambda(n + h)$; (2) substituting the uniform Hardy–Littlewood prime-pair asymptotic $\mathfrak{S}(h)\,x + O_\varepsilon(x^{1/2+\varepsilon})$ for $1 \le h \ll N / T$; (3) evaluating the resulting singular-series average $\sum_{h \le H} (H - h) \mathfrak{S}(h) = \tfrac{1}{2} H^2 - \tfrac{1}{2} H \log H + O(H)$ (Montgomery 1973, Section 3; Goldston–Gonek 1998, Section 5) to show that the off-diagonal main term contributes $(1 - |\alpha|) \frac{T}{2\pi}\log T$, yielding $|\alpha| + (1 - |\alpha|) = 1$ for $1 \le |\alpha| < 2$; and (4) tracking why the $O_\varepsilon(x^{1/2 + \varepsilon})$ error term restricts the deduction to $|\alpha| < 2$.

## Sources

- D. A. Goldston and S. M. Gonek, *Mean value theorems for long Dirichlet polynomials and tails of Dirichlet series*, [Acta Arith. 84 (1998), no. 2, 155–192](https://bibliotekanauki.pl/articles/1390767.pdf), Sections 1 and 5.
- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Section 3, pp. 188–192.
- E. B. Bogomolny and J. P. Keating, *Gutzwiller's trace formula and spectral statistics: beyond the diagonal approximation*, [Phys. Rev. Lett. 77 (1996), 1472–1475](https://doi.org/10.1103/PhysRevLett.77.1472).
