
# Bargained wages fall with firm size

In the [search economy with multi-worker firms](search-economy-with-multi-worker-firms.md), let the wage be given by [the bargaining formula](bargained-wages-average-inframarginal-products.md), and suppose $R(t) = r V^u(t) - V^u_t(t) > 0$. Then $w(n, t; z)$ is strictly positive and strictly decreasing in $n$, with

$$\lim_{n \to 0} w(n, t; z) = (1 - \varphi) R(t) + \varphi \lim_{n \to 0} y'(n; z), \qquad \lim_{n \to \infty} w(n, t; z) = (1 - \varphi) R(t) + \varphi \lim_{n \to \infty} y'(n; z).$$

The flow profit $\pi(n, t; z) = y(n; z) - n\, w(n, t; z)$ is strictly concave in $n$, with $\pi(n, t; z) \to 0$ as $n \to 0$. If $\lim_{n \to \infty} y'(n; z) < R(t)$, then $\pi(n, t; z) \to -\infty$ as $n \to \infty$ and $\pi(\cdot, t; z)$ has a finite maximizer; if moreover $\lim_{n \to 0} y'(n; z) > R(t)$, the maximizer is positive.

## Depends on

- [Search economy with multi-worker firms](search-economy-with-multi-worker-firms.md)
- [Bargained wages average inframarginal products](bargained-wages-average-inframarginal-products.md)

## Proof depends on

- [Bargained wages average inframarginal products](bargained-wages-average-inframarginal-products.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- with

    $$\psi(n) = \int_0^n \nu^{(1 - \varphi)/\varphi} y'(\nu; z)\, d\nu / \int_0^n \nu^{(1 - \varphi)/\varphi}\, d\nu,$$

    so that $w = (1 - \varphi) R + \varphi \psi$: $\psi > 0$, and

    $$\varphi\, \psi'(n) = \frac1\varphi n^{-(1 + \varphi)/\varphi} \int_0^n \nu^{(1 - \varphi)/\varphi} [y'(n; z) - y'(\nu; z)]\, d\nu < 0$$

    by strict concavity of $y$ (proof obligation);

- $\psi$ is a weighted average of $y'$ on $(0, n)$, which gives the limit at $0$; and $y'(n; z) < \psi(n) < y(n; z)/n$ with $y(n; z)/n$ and $y'(n; z)$ having the same limit at infinity gives the limit at infinity (proof obligation);
- $\pi_n = (1 - \varphi)(\psi - R)$, so $\pi$ is strictly concave; $n w \to 0$ as $n \to 0$ by Assumption 1, and the conditions on the limits of $y'$ give the behavior at infinity and the location of the maximizer (proof obligation).

## Sources
- D. Acemoglu and W. B. Hawkins, "Search with multi-worker firms", *Theoretical Economics* 9(3):583–628, 2014, <https://doi.org/10.3982/TE1061> (version read: the typeset journal article): Section 3.2, Lemma 2 and the statement on flow profits after it, and the proof in Appendix A.
