# Randomized Kaczmarz method

The Kaczmarz method solves a consistent linear system $Ax = b$ by projecting the current iterate onto the solution hyperplane of one equation at a time. Choosing the equation at random, with probability proportional to the squared norm of its row, makes the expected squared error decrease geometrically, at a rate set by the scaled condition number $\|A\|_F/\sigma_{\min}(A)$ and independent of the number of equations.

- [Randomized Kaczmarz method converges in expectation](randomized-kaczmarz-converges-in-expectation.md)

## Related topics

- [Projection methods for linear systems](../../../Analysis/numerical-analysis/stationary-iterative-methods/projection-methods-for-linear-systems/README.md)
- [Randomized range finder](../randomized-range-finder/README.md)
- [Randomized trace estimation](../randomized-trace-estimation/README.md)
