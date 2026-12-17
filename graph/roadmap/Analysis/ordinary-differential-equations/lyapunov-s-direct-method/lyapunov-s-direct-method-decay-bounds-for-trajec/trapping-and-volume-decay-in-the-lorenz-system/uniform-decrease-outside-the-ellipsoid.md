# Uniform decrease outside the Lorenz ellipsoid

Fix $\sigma,r,b>0$. There exists $\delta>0$ such that at every point $u\notin E_1$, including on its boundary, the derivative of $L$ along the Lorenz vector field at $u$ is at most $-\delta$. The same $\delta$ works for every such $u$.

## Depends on

- [Lorenz system with positive parameters](lorenz-system-with-positive-parameters.md)
- [Shifted quadratic function for the Lorenz system](shifted-quadratic-function.md)
- [Lorenz ellipsoid from the region of nondecrease](ellipsoid-from-the-nondecrease-region.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative of the shifted Lorenz quadratic](derivative-of-the-shifted-quadratic.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

- Prove that at every $u=(x,y,z)\in\mathbb R^3$ the derivative of $L$ along the Lorenz vector field equals $-2\sigma\bigl(rx^2+y^2+b(z-r)^2-br^2\bigr)$ (stated without proof in Teschl, 2012, author-hosted preliminary version, §8.2, (8.26), p. 236).
- Prove that the set $E$ is compact, so that $M=\max_{u\in E}L(u)$ is finite (used without proof in Teschl, 2012, author-hosted preliminary version, §8.2, p. 236).
- Prove that every point of $\mathbb R^3$ outside $E_1$ lies outside $E$ (stated without proof in Teschl, 2012, author-hosted preliminary version, §8.2, p. 236).
- Prove that the set of $u\in\mathbb R^3$ with $L(u)\ge M+1$ at which the derivative of $L$ along the Lorenz vector field is at least $-1$ is compact (not covered in Teschl, 2012, author-hosted preliminary version, §8.2, p. 236).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=247), AMS Graduate Studies in Mathematics 140, §8.2, p. 236, uniform negative derivative estimate between (8.26) and (8.27).
- Read in the author-hosted preliminary version of Teschl's book (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
