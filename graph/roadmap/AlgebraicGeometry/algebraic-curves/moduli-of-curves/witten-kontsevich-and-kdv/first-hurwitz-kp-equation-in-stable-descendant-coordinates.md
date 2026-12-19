# The first Hurwitz KP equation in stable descendant coordinates

**Lemma (Kazarian–Lando, §2.3, Eq. (9)).** For each $g\ge 0$, $n\ge 1$, and tuple of positive integers $b_1,\ldots,b_n$, let $h_{g;b_1,\ldots,b_n}$ count connected genus-$g$ ramified covers of $\mathbb P^1$ with fixed branch points, labelled preimages of local degrees $b_1,\ldots,b_n$ over one distinguished target point, and only simple ramification elsewhere. Each cover is weighted by the reciprocal of the order of its automorphism group. Let $H(\beta;\mathbf p)$ be the series obtained by summing $h_{g;b_1,\ldots,b_n}\beta^m p_{b_1}\cdots p_{b_n}/(m!n!)$ over these genera and ordered tuples, where $m=2g-2+n+\sum_i b_i$ is the number of simple branch points. Include the genus-zero terms with one and two preimages over the distinguished point. Assume $H$ satisfies the first KP equation in the power sums $\mathbf p=(p_1,p_2,\ldots)$:

$$
\partial_{p_3}\partial_{p_1}H-\partial_{p_2}^2H
=\frac12(\partial_{p_1}^2H)^2+\frac1{12}\partial_{p_1}^4H.
$$

Remove the two unstable contributions to obtain $H_{\mathrm{st}}$. For $\mathbf t=(t_0,t_1,\ldots)$, let $G=G_{\mathrm{st}}(\beta;\mathbf t)$ be the result of substituting

$$
p_b=\sum_{d\ge b-1}
\frac{(-1)^{d+1-b}}{(d+1-b)!\,b^{b-1}}
\beta^{-b-(2d+1)/3}t_d\qquad (b\ge 1)
$$

into $H_{\mathrm{st}}$. Subscripts on $G$ denote partial derivatives in the indicated $t_i$ variables, with $\beta$ fixed. Then

$$
G_{01}-\frac12 G_{00}^2-\frac1{12}G_{0000}
+\beta^{2/3}(9G_{02}-4G_{11})=0.
$$

## Proof

For the sum of the two removed contributions, the derivatives $\partial_{p_1}^2$, $\partial_{p_2}^2$, and $\partial_{p_3}\partial_{p_1}$ are respectively $\beta^2/2$, $\beta^4$, and $9\beta^4/8$, and the fourth $p_1$ derivative vanishes (Kazarian–Lando, §2.2, after Eq. (7)). The contributions independent of $H_{\mathrm{st}}$ cancel in the first KP equation; the square on its right contributes the cross term $(\beta^2/2)\partial_{p_1}^2H_{\mathrm{st}}$.

For the displayed substitution, the chain rule gives the following operators in descendant coordinates (Kazarian–Lando, §2.3, immediately before Eq. (9)):

$$
\begin{aligned}
\partial_{p_1}&=\beta^{4/3}\partial_{t_0},\\
\partial_{p_2}&=2\beta^{7/3}\partial_{t_0}+2\beta^{9/3}\partial_{t_1},\\
\partial_{p_3}&=\tfrac92\beta^{10/3}\partial_{t_0}+9\beta^{12/3}\partial_{t_1}+9\beta^{14/3}\partial_{t_2}.
\end{aligned}
$$

Thus $(\partial_{p_3}\partial_{p_1}-\partial_{p_2}^2)H_{\mathrm{st}}$ becomes $\tfrac12\beta^{14/3}G_{00}+\beta^{16/3}G_{01}+\beta^{18/3}(9G_{02}-4G_{11})$. The cross term becomes $\tfrac12\beta^{14/3}G_{00}$ and cancels the first summand. Both the square of the stable second derivative and the fourth derivative carry a factor of $\beta^{16/3}$. Dividing by that factor gives the displayed identity (Kazarian–Lando, §2.3, Eq. (9)).

## Depends on

- [The descendant free energy as the stable Hurwitz constant term](descendant-free-energy-as-stable-hurwitz-constant-term.md)

## Sources

- M. E. Kazarian and S. K. Lando, *An algebro-geometric proof of Witten's conjecture*, J. Amer. Math. Soc. 20 (2007), 1079–1089, [doi:10.1090/S0894-0347-07-00566-8](https://doi.org/10.1090/S0894-0347-07-00566-8); [arXiv:math/0601760v1](https://arxiv.org/pdf/math/0601760v1), §2.1, Hurwitz numbers and Eq. (3) (p. 3) and Eq. (5) (p. 4), §2.2, Eqs. (7)–(8) and the unstable derivative formulas (p. 5), and §2.3, Eq. (9) and its derivation (p. 7).
