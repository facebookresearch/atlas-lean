# Holomorphic extension of the Euclidean heat kernel

Fix $n\ge1$ and $y\in\mathbb R^n$. For real $t>0$ and $x\in\mathbb R^n$ set

$$
p_t(x-y)=(2\pi t)^{-n/2}\exp\!\left(-\frac{|x-y|^2}{2t}\right).
$$

There is a jointly holomorphic function of $(\tau,z)$ on $\{\tau\in\mathbb C:\operatorname{Re}\tau>0\}\times\mathbb C^n$ whose value at each real pair $(t,x)$ in this domain is $p_t(x-y)$. Here holomorphic means complex Fréchet differentiable at every point of the indicated open set.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Fundamental solution of the heat equation](../heat-kernel.md): Driver’s kernel is this one at time $t/2$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Composition of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=172), UC San Diego lecture notes, June 9, 2003, Chapter 45, proof of Proposition 45.2(1), printed p. 950 (continuation in the time and space variables); equation (45.3), printed p. 949 (normalization).
