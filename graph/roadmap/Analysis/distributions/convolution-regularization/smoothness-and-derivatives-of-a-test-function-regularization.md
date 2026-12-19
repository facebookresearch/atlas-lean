# Smoothness and derivatives of a distribution convolved with a test function

Let $T$ be a distribution on $\mathbb R^n$ and $k\in C_c^\infty(\mathbb R^n;\mathbb C)$. Then $T*k$ is smooth. For any multi-index $\alpha\in\mathbb N_0^n$, its classical derivative can be computed by differentiating either factor:

$$
\partial^\alpha(T*k)=(\partial^\alpha T)*k=T*(\partial^\alpha k).
$$

Here $\partial^\alpha T$ is the distribution whose value on a test $h$ is $(-1)^{|\alpha|}\langle T,\partial^\alpha h\rangle$.

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md): the sign in the distributional derivative.
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): convergence on a common compact support.
- [Smoothness of a distribution pairing with a properly supported test family](smoothness-of-properly-supported-test-pairing.md)
- [Proper projection for translates of a compactly supported test function](proper-projection-for-translates-of-a-compactly-supported-test-function.md)

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=69), 1 December 2026, §6.1.1, Theorem 6.4, (6.10), p. 69 (the compactly supported kernel case; (6.11) verifies properness of the projection); Proposition 6.3, pp. 68–69; §3.1, (3.2), p. 38.
