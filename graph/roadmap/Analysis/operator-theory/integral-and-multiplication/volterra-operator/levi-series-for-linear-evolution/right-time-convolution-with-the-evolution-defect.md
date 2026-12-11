# Right time convolution with the defect of an approximate evolution

Let $V$ be a finite-dimensional normed vector space, $L:V\to V$ linear, and $K(t):V\to V$ a differentiable family of linear operators with $K(0)=I$. For the evolution $P'=LP$, the defect of $K$ in Levi’s convention is

$$R(t)=LK(t)-K'(t).$$

The associated time convolution acts on operator-valued functions $f$ by

$$(Qf)(t)=\int_0^t f(t-s)\,R(s)\,ds$$

when the integral exists. Multiplication is composition of endomorphisms; $R(s)$ is the right-hand factor.

## Depends on

- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=367), UC San Diego lecture notes, June 9, 2003, Chapter 60, (60.1)–(60.4), printed p. 1145.
