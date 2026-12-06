# Non-collision of Dyson Brownian motion and matrix Brownian motion eigenvalues

For every $\beta \ge 1$ and initial configuration $\lambda(0) \in \overline{\Delta_N}$, the Dyson SDE has a unique strong non-colliding solution on $(0, \infty)$, and for $\beta \in \{1, 2\}$ it is the eigenvalue process of matrix Brownian motion.

Fix $N \ge 2$ and $\beta \ge 1$.

1. **Global strong well-posedness and non-collision:** for any initial point $\lambda(0) \in \Delta_N$ (and by approximation for any $\lambda(0) \in \overline{\Delta_N}$), there exists a unique strong solution $\lambda(t)$ to the Dyson Brownian motion SDE such that almost surely $\lambda_1(t) < \lambda_2(t) < \dots < \lambda_N(t)$ for all $t > 0$ (no collisions ever occur at positive times).

2. **Matrix Brownian motion representation:** for $\beta = 1$ (respectively $\beta = 2$), let $H(t) = H(0) + B^{\,\mathrm{sym}}(t)$ be real symmetric (respectively complex Hermitian) matrix Brownian motion with independent entry Brownian motions scaled so $\mathbb{E}[(B_{ij}(t))^2] = (1 + \delta_{ij}) t / N$ for $\beta = 1$ (or $\mathbb{E}[|B_{ij}(t)|^2] = t / N$ for $\beta = 2$). Then the ordered eigenvalue process $(\lambda_1(H(t)), \dots, \lambda_N(H(t)))_{t \ge 0}$ satisfies the Dyson Brownian motion SDE with parameter $\beta$.

## Depends on

- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Theorem 4.3.2 and Proposition 4.3.5 (pp. 249–256).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028), Chapter 12, Section 12.1.
