# Polynomial diffusions

Let $E \subseteq \mathbb{R}^d$ be a state space, $a$ a map into the symmetric $d \times d$ matrices whose entries are polynomials of degree at most $2$, $b$ a vector field
whose entries are polynomials of degree at most $1$, and $\mathcal G f = \frac12\mathrm{Tr}(a\nabla^2f) + b^{\top}\nabla f$. If $\mathcal G$ is well defined on the polynomials on $E$, that is,
$\mathcal G f = 0$ on $E$ for every polynomial $f$ that vanishes on $E$, then $\mathcal G$ maps the polynomials on $E$ of degree at most $n$ into
themselves for every $n$, and a polynomial diffusion on $E$ is an $E$-valued solution of $dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t$ with
$\sigma\sigma^{\top} = a$ on $E$. For a second-order operator that is well defined on the polynomials on $E$, mapping the polynomials of degree
at most $n$ into themselves for every $n$ is equivalent to doing so for $n = 1$ and $n = 2$, and to its coefficients
restricted to $E$ being polynomials of degree at most $2$ (second-order part) and at most $1$ (first-order part).

## Idea

Because the generator preserves each finite-dimensional space of polynomials, its action on polynomials of degree at most $n$ is a
linear map of a finite-dimensional space; Filipović and Larsson use this for moment computations (see Sources). Existence,
uniqueness and boundary behaviour on the chosen state space are separate questions.

## Statements

- [Polynomial diffusion](polynomial-diffusion.md)
- [Second-order operators that preserve polynomial degree](second-order-operators-preserving-polynomial-degree.md)

## Sources

- D. Filipović and M. Larsson, "Polynomial diffusions and applications in finance", *Finance and Stochastics* 20(4):931–972, 2016, <https://doi.org/10.1007/s00780-016-0304-4>, Sections 1–2. The text read is the identified accepted manuscript (arXiv v6, March 13, 2016, marked "forthcoming in Finance and Stochastics").
