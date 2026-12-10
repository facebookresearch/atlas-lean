# Removing the heights from the Gaudron–Rémond isogeny bound

**Removing the heights from the Gaudron–Rémond isogeny bound** (Gaudron and Rémond,
Lemme 9.4). Let $g \ge 1$ be a natural number and let $D \ge 1$, $h$ and $M \ge 1$ be real
numbers. Put $P = P(g, D, M)$ (see `GaudronRemond.boundP`) and
$Q = (9g)^{96 g^4} P^{2^{10} g^3}$, and suppose that $M \le \max(h + \frac12 \log Q, 1)$. Then

$$Q \le \Bigl( (14 g)^{64 g^2} \, D \, \max(h, \log D, 1)^2 \Bigr)^{2^{10} g^3}.$$

In the paper, $D = [k : \mathbb{Q}]$ is the degree of a number field $k$, $h = h_F(A)$ is the
stable Faltings height of an abelian variety $A$ of dimension $g$ over $k$, and the right-hand
side is the constant $\kappa(A)$ of p. 2058. The hypothesis $M \le \max(h + \frac12 \log Q, 1)$ is
the input that the paper draws from Raynaud's estimate for the Faltings height of an isogenous
abelian variety. The paper also uses Bost's lower bound $h \ge -\frac32 g$ to drop the maximum;
the statement here needs no lower bound on $h$.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, Lemme 9.4 and its proof, pp. 2100–2101, with $P$ defined on p. 2098 and $\kappa(A)$ on p. 2058, <https://doi.org/10.1215/00127094-2782528>.
