
# Bargained wages average inframarginal products

In the [search economy with multi-worker firms](search-economy-with-multi-worker-firms.md), suppose that Assumption 1 holds and that, for fixed $t$ and $z$, the values $J$ and $V$ are twice continuously differentiable in $(n, t)$ for $n > 0$ and satisfy the bargaining condition and the firm's and worker's value equations for all $n > 0$. Then the only wage function with $\limsup_{n \to 0} |n\, w(n, t; z)| < \infty$ is

$$w(n, t; z) = (1 - \varphi)\bigl[r V^u(t) - V^u_t(t)\bigr] + \varphi\, \frac{\int_0^n \nu^{(1 - \varphi)/\varphi}\, y'(\nu; z)\, d\nu}{\int_0^n \nu^{(1 - \varphi)/\varphi}\, d\nu}.$$

## Depends on

- [Search economy with multi-worker firms](search-economy-with-multi-worker-firms.md)

## Proof depends on

The proof is a computation; it cites no outside theorem.

*The wage equation.* Rearrange the worker's value equation, replace $V - V^u$ and its derivatives by $\varphi J_n/(1 - \varphi)$ and its derivatives, and compare with the derivative in $n$ of the firm's value equation, using the envelope property of the maximized vacancy term. This gives

$$w + \varphi\, n\, w_n = \varphi\, y'(n; z) + (1 - \varphi)\bigl[r V^u - V^u_t\bigr].$$

*Integration.* Multiplying by $n^{(1 - \varphi)/\varphi}/\varphi$ makes the left side the derivative of $n^{1/\varphi} w$ up to the term in $r V^u - V^u_t$, so

$$w = (1 - \varphi)\bigl[r V^u - V^u_t\bigr] + n^{-1/\varphi}\Bigl(c_0 + \int_0^n \nu^{(1 - \varphi)/\varphi}\, y'(\nu; z)\, d\nu\Bigr)$$

for a constant $c_0$, the integral being finite by Assumption 1. Boundedness of $n w$ as $n \to 0$ forces $c_0 = 0$, and

$$n^{-1/\varphi} = \varphi \bigl(\int_0^n \nu^{(1 - \varphi)/\varphi}\, d\nu\bigr)^{-1}$$

gives the formula.

## Sources
- D. Acemoglu and W. B. Hawkins, "Search with multi-worker firms", *Theoretical Economics* 9(3):583–628, 2014, <https://doi.org/10.3982/TE1061> (version read: the typeset journal article): Section 3.2, Lemma 1 with (16), and its proof in Appendix A.
