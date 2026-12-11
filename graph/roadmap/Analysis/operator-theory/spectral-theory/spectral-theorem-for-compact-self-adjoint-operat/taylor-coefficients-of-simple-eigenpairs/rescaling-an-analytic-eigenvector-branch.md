# Rescaling an analytic eigenvector branch

Let $x(t)=x_0+t x_1+t^2 x_2+O(t^3)$ be the vector in a simple eigenpair branch, with eigenvalue $\lambda(t)$. Multiply it by an analytic scalar $c(t)=1+t c_1+t^2 c_2+O(t^3)$. Near zero the product remains an eigenvector for $\lambda(t)$ and has expansion

$$
c(t)x(t)=x_0+t(x_1+c_1x_0)+t^2(x_2+c_1x_1+c_2x_0)+O(t^3).
$$

In particular, fixing the zeroth-order vector alone does not fix the component along $x_0$ of each successive vector coefficient. The vector remainder is measured in the Hilbert norm.

## Depends on

- [Taylor data for a simple eigenpair](taylor-data-for-a-simple-eigenpair.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Expansion

Attach multiplication of the scalar and vector Taylor expansions in the normalization discussion following (9.32), §9.6, p. 237.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=23), World Scientific, §9.6, p. 237, normalization discussion and rescaled eigenvector expansion following (9.32).
