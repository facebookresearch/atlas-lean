# Cohen–Blum upper bound for the burnt pancake diameter

For every integer $n \ge 10$, the burnt pancake diameter satisfies $g(n) \le 2n - 2$, improving the $2n + 3$ bound of Gates and Papadimitriou.

For every integer $n \ge 10$, the diameter $g(n)$ of the burnt pancake Cayley graph $BP_n$ satisfies

$$g(n) \le 2n - 2.$$

The threshold $n \ge 10$ is necessary for the $-2$ savings: exact values satisfy $g(1) = 1$ and $g(n) = 2n$ for $2 \le n \le 5$ (for example, $g(2) = 4 > 2(2) - 2 = 2$). Earlier, Gates and Papadimitriou (1979, Theorem 3) established the bound $g(n) \le 2n + 3$ for all $n \ge 1$.

## Depends on

- [Burnt pancake Cayley graph on the hyperoctahedral group](burnt-pancake-cayley-graph.md)

## Proof depends on

- [Burnt pancake Cayley graph on the hyperoctahedral group](burnt-pancake-cayley-graph.md)

## Remarks

Cibulka (2011), *On average and highest number of flips in pancake sorting*, Theoret. Comput. Sci. 412(8–10), 822–834, [DOI: 10.1016/j.tcs.2010.11.028](https://doi.org/10.1016/j.tcs.2010.11.028), established an average-case burnt-pancake sorting bound of $\frac{7}{4} n + O(1)$ flips, proved the lower bound $g(n) \ge \lfloor (3n + 3)/2 \rfloor$ for $n \ge 15$, and showed that $-I_{15}$ is not a worst-case burnt stack.

## Sources

- D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes*, Discrete Appl. Math. 61(2) (1995), 105–120, Abstract and Section 3, [DOI: 10.1016/0166-218x(94)00009-3](https://doi.org/10.1016/0166-218x(94)00009-3).
- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete Math. 27(1) (1979), 47–57, Theorem 3, [DOI: 10.1016/0012-365x(79)90068-2](https://doi.org/10.1016/0012-365x(79)90068-2).
