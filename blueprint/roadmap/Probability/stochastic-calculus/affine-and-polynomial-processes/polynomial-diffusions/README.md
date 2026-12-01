# Polynomial diffusions

For a diffusion $dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t$ on a state space $E \subseteq \mathbb{R}^d$ whose drift is affine and whose
diffusion matrix $a = \sigma\sigma^{\top}$ is quadratic in the state, the generator $\mathcal G f = \frac12\mathrm{Tr}(a\nabla^2f) + b^{\top}\nabla f$ maps
polynomials of each degree on $E$ to polynomials of the same degree. A second-order operator does so for every degree as soon
as it does so for degrees one and two, which happens exactly when its coefficients are quadratic and affine on $E$.

## Idea

Because the generator preserves each finite-dimensional space of polynomials, its action on polynomials of degree at most $n$ is a
linear map of a finite-dimensional space; Filipović and Larsson use this for moment computations (see Sources). Existence,
uniqueness and boundary behaviour on the chosen state space are separate questions.

## Statements

- [Polynomial diffusion](polynomial-diffusion.md)
- [Second-order operators that preserve polynomial degree](second-order-operators-preserving-polynomial-degree.md)

## Sources

- D. Filipović and M. Larsson, "Polynomial diffusions and applications in finance", *Finance and Stochastics* 20(4):931–972, 2016, <https://doi.org/10.1007/s00780-016-0304-4>, Sections 1–2. The text read is the identified accepted manuscript (arXiv v6, March 13, 2016, marked "forthcoming in Finance and Stochastics").
