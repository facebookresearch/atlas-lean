# Vector-valued tempered distributions

Let $E$ be a real normed vector space and $F$ a complex module with an additive commutative group structure and a topology. An $F$-valued tempered distribution on $E$ is a continuous complex-linear map from the complex-valued Schwartz functions on $E$ to $F$. Schwartz functions are smooth test functions whose derivatives of every order decay rapidly at infinity. Mathlib equips the space of distributions with pointwise convergence on test functions. A zero-dimensional $E$ is allowed; when $F$ is the zero module the only distribution is zero.

## Idea

Continuity of an individual distribution refers to the Schwartz topology on its input. The topology on the space of distributions answers a different question: a family converges there when its values converge on every fixed test function.

## Statements

- [Continuous complex-linear maps on Schwartz test functions](continuous-complex-linear-maps-on-schwartz-test.md)
