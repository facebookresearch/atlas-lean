# The degree bound with $c_1(b) c_2(b)$

Let $b \ge 1$ be an integer and $D \ge 1$,
$M \ge 1$, $x > 0$ real numbers with

$$x \le 50\, e^{12.5} (4b)^{64 b^2 + 12} b^6\, D M \,(2568 M + 16 \log x).$$

Then $x \le c_1(b)\, c_2(b)\, D M \max(M, \log D)$, for the constants
$c_1(b) = 1600\, e^{12.5} (4b)^{64 b^2 + 12} b^6$ (`GaudronRemond.c₁`) and
$c_2(b) = 174 + \log 800 + (64 b^2 + 12) \log(4b) + 6 \log b$ (`GaudronRemond.c₂`).

The hypothesis is $x \le u(v + \log x)$ with $u = 800\, e^{12.5} (4b)^{64 b^2 + 12} b^6 D M$ and
$v = 160.5\, M$. Gaudron and Rémond's Lemme 8.5 (`Real.le_two_mul_mul_log_add_of_le_mul_add_log`)
gives $x \le 2u(\log u + v)$, and $\log M \le M - 1$ with $M, \max(M, \log D) \ge 1$ bounds
$\log u + v$ by $c_2(b) \max(M, \log D)$.

In Gaudron and Rémond's proof of their Proposition 8.2, $x = (\deg H)^{1/h}$, $D = [k : \mathbb{Q}]$
and $M = \max(1, h_F(A), h_F(B))$.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>, the proof of Proposition 8.2, pp. 2096–2097 (the inequality for $x$, the application of Lemme 8.5 with these $u$ and $v$, and the simplification by $\log M \le M - 1$).
