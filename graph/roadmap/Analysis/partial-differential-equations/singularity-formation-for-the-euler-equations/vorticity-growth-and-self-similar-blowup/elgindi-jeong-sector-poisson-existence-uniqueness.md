# Elgindi–Jeong sector Poisson existence and uniqueness

Fix $0<\beta<1/2$. For every bounded function $f$ on the [sector](elgindi-jeong-sector.md) $\Omega_\beta$ there exists exactly one solution $\Psi$ of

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

- [Elgindi–Jeong sector](elgindi-jeong-sector.md)
- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)

## Proof depends on

- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)

## Expansion

- Prove that $\lim_{R\to\infty}\int_{\Omega_\beta\cap\{|w|<R\}}G_\beta(z,w)f(w)\,dw$ converges for each fixed $z\in\Omega_\beta$, using the integrable logarithmic singularity at $w=z$, decay of order $|w|^{-1/\beta}$ at infinity, and $1/\beta>2$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that differentiation of this Green integral and the substitution $w=|z|\zeta$ give $\frac{|\nabla\Psi(z)|}{|z|} \le \frac{\|f\|_{L^\infty}}{4\pi\beta} \int_{\Omega_\beta} \frac{|\overline{\zeta^{1/\beta}}-\zeta^{1/\beta}|} {|(z/|z|)^{1/\beta}-\overline{\zeta^{1/\beta}}| |(z/|z|)^{1/\beta}-\zeta^{1/\beta}|}\,d\zeta$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that the rescaled integral in the preceding step is bounded by a constant depending only on $\beta$, uniformly in $z\in\Omega_\beta$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that the resulting bound $|\nabla\Psi(z)|\le C_\beta\|f\|_{L^\infty}|z|$ yields $|\Psi(z)|\le C_\beta\|f\|_{L^\infty}|z|^2$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that the Green integral belongs to $W_{\mathrm{loc}}^{2,p}(\Omega_\beta)$ for every finite $p$ (stated without proof in Elgindi and Jeong, 2020, Section 3.1, Existence and uniqueness for the Poisson problem lemma).
- Prove that a harmonic difference $H$ with zero values on the sector rays has the boundary representation $H(z)=\int_{\partial B_0(R)\cap\Omega_\beta}\operatorname{Re}[\partial_wG_\beta^R(z,w)\overline w/R]H(w)\,d\sigma(w)$ for $|z|<R$, where $d\sigma$ is arc length (stated without proof in Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that for fixed $z$ and sufficiently large $R$, the differentiated boundary kernel satisfies $|\operatorname{Re}[\partial_wG_\beta^R(z,w)\overline w/R]|\le C_zR^{-1/\beta-1}$ on $|w|=R$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that the boundary contribution for $|H(w)|\le C|w|^2\log(e+|w|)$ is bounded by $C_zR^{2-1/\beta}\log(1+R)$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).
- Prove that $R^{2-1/\beta}\log(1+R)\to0$ as $R\to\infty$ for $0<\beta<1/2$ (Elgindi and Jeong, 2020, Section 3.1, proof of the Existence and uniqueness for the Poisson problem lemma).

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5)): Section 3.1, Existence and uniqueness for the Poisson problem lemma and its proof.
