# Lower bound for the burnt pancake diameter

For every integer $n \ge 2$, the burnt pancake diameter satisfies $g(n) \ge \frac{3}{2} n$, established by bounding the flip distance of the all-negated identity $-I_n = (-1, -2, \dots, -n)$.

For every integer $n \ge 2$, the diameter $g(n)$ of the burnt pancake Cayley graph $BP_n$ satisfies

$$g(n) \ge \frac{3}{2} n$$

(equivalently, $g(n) \ge \lceil 3n / 2 \rceil$). The hypothesis $n \ge 2$ is necessary because $g(1) = 1 < 3/2$. The lower bound is established by tracking signed adjacencies of the reversed-sign identity $-I_n = (-1, -2, \dots, -n)$, where no single signed prefix reversal can eliminate two breakpoints simultaneously until a preceding flip creates an appropriately oriented pair.

## Depends on

- [Burnt pancake Cayley graph on the hyperoctahedral group](burnt-pancake-cayley-graph.md)

## Proof depends on

- [Burnt pancake Cayley graph on the hyperoctahedral group](burnt-pancake-cayley-graph.md)

## Remarks

Heydari and Sudborough (1997), [DOI: 10.1006/jagm.1997.0874](https://doi.org/10.1006/jagm.1997.0874), proved the upper bound $d(-I_n) \le \lfloor (3n + 3)/2 \rfloor$ for $n \equiv 3 \pmod 4$, and Cibulka (2011), [DOI: 10.1016/j.tcs.2010.11.028](https://doi.org/10.1016/j.tcs.2010.11.028), proved the lower bound $g(n) \ge \lfloor (3n + 3)/2 \rfloor$ for $n \ge 15$.

## Sources

- D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes*, Discrete Appl. Math. 61(2) (1995), 105–120, Abstract and Section 2, [DOI: 10.1016/0166-218x(94)00009-3](https://doi.org/10.1016/0166-218x(94)00009-3).
- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete Math. 27(1) (1979), 47–57, Theorem 3, [DOI: 10.1016/0012-365x(79)90068-2](https://doi.org/10.1016/0012-365x(79)90068-2).
