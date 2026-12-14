# Elgindi–Jeong sector Poisson existence and uniqueness

**Lemma (Existence and uniqueness for the Poisson problem).** Fix $0<\beta<1/2$. For every bounded function $f$ on $\Omega_\beta$, including $f\equiv0$, there exists exactly one solution $\Psi$ of

$$
\begin{cases}
\Delta\Psi=f & \text{in }\Omega_\beta,\\
\Psi=0 & \text{on }\partial\Omega_\beta,
\end{cases}
$$

in the class specified by $\Psi\in W_{\mathrm{loc}}^{2,p}(\Omega_\beta)$ for all finite $p$ and

$$
|\Psi(x)|\le C|x|^2\log(e+|x|),
\qquad x\in\Omega_\beta,
$$

for some finite constant $C$ independent of $x$.

## Depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)
- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)

## Proof depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)
- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)
- Section 3.1, Poisson lemma proof: the limiting Green integral over $\Omega_\beta\cap\{|w|<R\}$, kernel decay, and $1/\beta>2$.
- Section 3.1, Poisson lemma proof: differentiation of the Green integral and the rescaled gradient integral giving at-most-quadratic growth.
- Section 3.1, Poisson lemma proof: the boundary representation of a harmonic difference on truncated sectors using $G_\beta^R$.
- Section 3.1, Poisson lemma proof: decay of the differentiated boundary kernel and the limit as $R\to\infty$.

## Expansion

Establish the harmonic boundary representation used as a well-known fact in the source, and the local $W^{2,p}$ regularity required by the statement. Resolve the truncated Green-function radius convention and the displayed absolute-value estimate for the unbounded kernel in the existence proof. Retain uniqueness in the stated logarithmic growth class.

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5), Section 3.1, Existence and uniqueness for the Poisson problem lemma and its proof).
