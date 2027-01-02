# Runge–Kutta stage residual at zero step

Fix a real $s$-stage Runge–Kutta tableau $(A,b,c)$, a point $(t_0,y_0)\in\mathbb R\times\mathbb R^d$, an integer $k\ge1$ and a $C^k$ field $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$. Write $V=(\mathbb R^d)^s$ and $G_0=(y_0,\ldots,y_0)$. Define the residual $F:\mathbb R\times V\to V$ by

$$F_i(h,G)=G_i-y_0-h\sum_{j=1}^s a_{ij} f(t_0+c_jh,G_j).$$

The map $F$ is of class $C^k$. Its zeros at each fixed $h$ are exactly the stage solutions. At zero step $F(0,G)=G-G_0$, so $F(0,G_0)=0$ and the partial derivative $D_G F(0,G_0)$ is the identity on $V$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): differentiate in the stage variable with the step fixed.

## Proof depends on

- [Linear maps on finite-dimensional spaces are continuous](../../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md)
- [Testing an affine map through its linear part](../../../../../Topology/topological-modules/continuity-of-an-affine-map-and-its-linear-part/testing-an-affine-map-through-its-linear-part.md)
- [A continuous affine map is smooth](../../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-affine-maps-and-coordinates/a-continuous-affine-map-is-smooth.md)
- [Regularity of a composite](../../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)
- [Testing smoothness in each coordinate](../../../../calculus-in-normed-spaces/smooth-maps/coordinatewise-smoothness-in-finite-products/testing-smoothness-in-each-coordinate.md)
- [Scalar multiplication of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/scalar-multiplication-on-sets.md): multiply the vector of weighted stage evaluations by the step size.
- [The linear part is the derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): apply to $G\mapsto F(0,G)$.

## Expansion

Assemble the evaluations into a tuple and apply the fixed linear map with matrix $A$ on the stage indices. At $h=0$ take the derivative of the resulting translation in $G$; no derivative of $f$ occurs in that partial derivative.

## Sources

Derived here from the stage equations of a general Butcher tableau.
