# Comparison of the constants of the polarized matrix lemma

For an integer $g \ge 1$ put

$$c_1(g) = \frac{\pi}{6} - \frac{g}{2} \cdot \frac{\log\bigl(11 \max(1, \log g!)\bigr)}{11 \max(1,
\log g!)}, \qquad c_2(g) = \frac{3}{2} + \frac{\max\bigl(0, \frac{g}{2} \log \frac{2 \pi^2 e}{3g} -
\frac{1}{2} \log g!\bigr)}{\max(1, \log g!)}.$$

Then $c_2(g) \le 11\, c_1(g)$ for every integer $g \ge 1$.

These are the constants of the proof of the [matrix lemma for polarized abelian
varieties](matrix-lemma-for-polarized-abelian-varieties.md) (Gaudron and Rémond, Proposition 3.6),
whose last step is this inequality. Their verification: by direct computation for $g \le 5$. For
$g \ge 6$, $c_2(g) = 3/2$, since $3 g\, g!^{1/g} \ge 18 \times 6!^{1/6} \ge 2 \pi^2 e$; and, using
$\log \log g! \le 2 \log g$ and $\log g! \ge g \log(g/e)$,

$$c_1(g) = \frac{\pi}{6} - \frac{g \log(11 \log g!)}{22 \log g!} \ge \frac{\pi}{6} - \frac{\log 11 +
2 \log g}{22 \log g - 22},$$

a function that increases for $g \ge 6$ and exceeds $3/22$ at $g = 6$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  the definitions of $c_1(g)$ and $c_2(g)$ and the end of the proof of Proposition 3.6, p. 10.
