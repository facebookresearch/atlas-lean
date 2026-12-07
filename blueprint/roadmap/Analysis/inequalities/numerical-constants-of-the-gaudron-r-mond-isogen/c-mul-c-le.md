# Numerical bound for the constant of the period theorem construction

For every integer
$b \ge 1$, with $c_1(b) = 1600\, e^{12.5} (4b)^{64 b^2 + 12} b^6$ and
$c_2(b) = 174 + \log 800 + (64 b^2 + 12) \log(4b) + 6 \log b$,

$$c_1(b)\, c_2(b) \le (8b)^{64 b^2}.$$

It is the product of `GaudronRemond.c₂_le` and `GaudronRemond.key_le_two_pow` with
$(4b)^{64 b^2}$.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>, the definitions of $c_1(b)$ and $c_2(b)$, p. 2096, and the estimate $c(b) \le (8b)^{64 b^2}$ for $c(b) = c_1(b) c_2(b)$, p. 2097.
