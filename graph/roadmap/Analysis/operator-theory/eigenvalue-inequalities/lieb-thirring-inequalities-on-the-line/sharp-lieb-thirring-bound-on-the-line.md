# Sharp scalar Lieb–Thirring bound on the line, as a statement

This is the statement that, for $1/2 < \gamma < 3/2$ and every real $W \in L^{\gamma + 1/2}(\mathbb R)$ with $W \ge 0$ almost everywhere, the [moment of the negative eigenvalues](weak-eigenvectors-and-spectral-moments-on-the-line.md) satisfies

$$
M_\gamma(W) \le C_\gamma \int_{\mathbb R} W^{\gamma + 1/2}, \qquad
C_\gamma = \left( \frac{\gamma - 1/2}{\gamma + 1/2} \right)^{\gamma - 1/2} \frac{\Gamma(\gamma + 1)}{\sqrt \pi\, \Gamma(\gamma + 3/2)} .
$$

It says that in this range the best constant for all negative eigenvalues together is the best constant for [a single eigenvector](one-eigenvector-bound-on-the-line.md). No smaller constant is possible, by [the case of a squared hyperbolic secant](equality-for-a-squared-hyperbolic-secant.md). The statement is scalar, and it does not say for which other $W$ equality holds.

It is a case of the Lieb–Thirring conjecture. Frank, Gontier and Lewin describe it in 2021 as supported by numerical experiments and open. The manuscript listed last claims a proof.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)

## Related topics

- [One-eigenvector Lieb–Thirring bound on the line](one-eigenvector-bound-on-the-line.md)
- [The negative spectrum of a squared hyperbolic secant and equality in the Lieb–Thirring bound](equality-for-a-squared-hyperbolic-secant.md)

## Expansion

A good expansion first finds a published proof of the bound, or gives one, and compares the statement with it; until then the page states a conjecture.

## Sources

- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.3 (not read; unverified), for the conjecture and its status in 2021.
- OpenAI, LiebThirring comparator, revision 3344da59991e, lines 81–95, name OAI.SharpLiebThirring.sharp_lieb_thirring (not read; unverified), for the formal statement.
- OpenAI, *Sharp one-dimensional Lieb–Thirring constants*, manuscript dated 23 September 2026, unrefereed (not read; unverified), for a claimed proof.
