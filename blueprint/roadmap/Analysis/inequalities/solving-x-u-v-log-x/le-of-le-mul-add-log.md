# The degree bound of the period theorem construction

Let $b \ge 1$ be an integer and
$D \ge 1$, $M \ge 1$, $x > 0$ real numbers with

$$x \le 50\, e^{12.5} (4b)^{64 b^2 + 12} b^6\, D M \,(2568 M + 16 \log x).$$

Then

$$x \le (8b)^{64 b^2} D M \max(M, \log D).$$

It combines `GaudronRemond.le_c₁_mul_c₂_mul_of_le_mul_add_log` with
`GaudronRemond.c₁_mul_c₂_le`, $c_1(b) c_2(b) \le (8b)^{64 b^2}$.

In Gaudron and Rémond's proof of their Proposition 8.2, $x = (\deg H)^{1/h}$ for the abelian
subvariety $H$ of dimension $h$ given by the period theorem, $D = [k : \mathbb{Q}]$ and
$M = \max(1, h_F(A), h_F(B))$, and this is their bound
$(\deg H)^{1/h} \le (8b)^{64 b^2} [k : \mathbb{Q}] M \max(M, \log [k : \mathbb{Q}])$.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>, the proof of Proposition 8.2, pp. 2096–2097.
