# The exponent computation of the isogeny bound

Let $g \ge 1$ be an integer,
$n_1, \dots, n_t, g_1, \dots, g_t, d_1, \dots, d_t$ natural numbers with
$\sum_{i=1}^t n_i g_i = g$, and $\nu, \nu_1, \dots, \nu_t$ real numbers with

$$\nu \le 2 g^2, \qquad d_i \le 2 g_i^2, \qquad d_i \nu_i \le 2 g_i^2 \quad (1 \le i \le t).$$

Let $P \ge 1$ and $L, L_1, \dots, L_t > 0$ be real numbers with

$$L \le 2^{-116} (9g)^{8g} P^{64 \nu}, \qquad L_i \le (9g)^{4g} P^{32 \nu_i} \quad
(1 \le i \le t).$$

Then

$$(10 g)^{5g}\, L^{4g} \prod_{i=1}^t L_i^{8 n_i^2 g_i d_i} \le (9g)^{96 g^4} P^{2^{10} g^3}.$$

In Gaudron and Rémond's setting $t \ge 1$, the $n_i, g_i, d_i$ are at least $1$ and
$\nu, \nu_i \ge 0$; the inequality does not need these hypotheses.

This is the computation of the proof of Lemme 9.3, with $L = \Lambda \Lambda'$, $L_i = \Lambda_i$,
$\nu = \nu(A)$ and $\nu_i = \nu(A_i)$, the bounds for $L$ and $L_i$ being those of Lemme 9.2.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>, the proof of Lemme 9.3, pp. 2099–2100 (the bound $g^{5g} (9g)^{32 g^2 + 32 g \sum_i n_i^2 g_i d_i} P^{256 (g \nu(A) + \sum_i n_i^2 g_i d_i \nu(A_i))}$, the bounds $d_i \le d_i \nu(A_i) \le 2 g_i^2$ and $\nu(A) \le 2 g^2$, and $g^{5g} \le (9g)^{32 g^2 (g^2 - 1)}$).
