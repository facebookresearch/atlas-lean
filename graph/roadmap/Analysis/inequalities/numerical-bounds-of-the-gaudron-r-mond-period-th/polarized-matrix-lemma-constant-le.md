# Comparison of the constants of the polarized matrix lemma

For an integer $g \ge 1$ put

$$c_1(g) = \frac{\pi}{6} - \frac{g}{2} \cdot \frac{\log\bigl(11 \max(1, \log g!)\bigr)}{11 \max(1,
\log g!)}, \qquad c_2(g) = \frac{3}{2} + \frac{\max\bigl(0, \frac{g}{2} \log \frac{2 \pi^2 e}{3g} -
\frac{1}{2} \log g!\bigr)}{\max(1, \log g!)}.$$

Then $c_2(g) \le 11\, c_1(g)$; both constants are written out in the statement.

These are the constants of Gaudron and Rémond's proof of the matrix lemma for polarized abelian
varieties (Proposition 3.6), whose last step is this inequality. The proof checks
$g \le 6$ one by one, with rational bounds for $\log 2$, $\log 3$, $\log 5$, $\log 11$ and
$\log \pi$. For $g \ge 7$ it uses $\log g! \ge g \log g - g$ (from $g^g / g! \le e^g$),
$\log g! \le g^2$ and $\log g \ge \log 7 \ge 35/18$: then the maximum in $c_2(g)$ is $0$, as
$2 \pi^2 e^2 \le 3 g^2$, and $g \log(11 \log g!) / (2 \log g!) \le 3.6$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the definitions of $c_1(g)$ and $c_2(g)$ and the end of the proof of Proposition 3.6, p. 10 ("on vérifie que $c_2(g) \le 11 c_1(g)$ pour tout $g \ge 1$").
