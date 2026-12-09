# Higher-order Suzuki fractal product formulas

Starting from the time-symmetric second-order Suzuki formula $S_2(t) = \prod_{\gamma=1}^\Gamma e^{-i(t/2) H_\gamma} \prod_{\gamma=\Gamma}^1 e^{-i(t/2) H_\gamma}$, the Suzuki fractal recursion $S_{2k}(t) = S_{2k-2}(u_k t)^2 S_{2k-2}((1 - 4 u_k) t) S_{2k-2}(u_k t)^2$ with $u_k = (4 - 4^{1/(2k-1)})^{-1}$ defines fractal product formulas $S_{2k}(t)$ for every integer $k \ge 2$.

Let $H = \sum_{\gamma=1}^\Gamma H_\gamma$ ($\Gamma \ge 1$) be a finite sum of Hermitian operators on a finite-dimensional complex Hilbert space $\mathcal{H}$, and let $t \in \mathbb{R}$.

**(1) First- and second-order formulas.** (Suzuki 1991, Section 2) The *first-order Lie–Trotter formula* is $S_1(t) = e^{-it H_\Gamma} \cdots e^{-it H_1} = \prod_{\gamma=\Gamma}^{1} e^{-it H_\gamma}$, and the *second-order symmetric Suzuki–Trotter (Strang) formula* is

$$
S_2(t) = \left(\prod_{\gamma=1}^{\Gamma} e^{-i \frac{t}{2} H_\gamma}\right)\left(\prod_{\gamma=\Gamma}^{1} e^{-i \frac{t}{2} H_\gamma}\right).
$$

**(2) Fractal recursion for order $2k$.** For every integer $k \ge 2$, define the real coefficient

$$
u_k = \frac{1}{4 - 4^{1/(2k - 1)}}
$$

and define recursively

$$
S_{2k}(t) = S_{2k-2}(u_k t)^2\, S_{2k-2}\bigl((1 - 4 u_k) t\bigr)\, S_{2k-2}(u_k t)^2.
$$

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)

## Sources

- M. Suzuki, *General theory of fractal path integrals with applications to many-body theories and statistical physics*, J. Math. Phys. 32 (1991), 400–407, Section II, equations (2.6)–(2.14). <https://doi.org/10.1063/1.529425>
- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Section II.A. <https://doi.org/10.1103/PhysRevX.11.011020>
