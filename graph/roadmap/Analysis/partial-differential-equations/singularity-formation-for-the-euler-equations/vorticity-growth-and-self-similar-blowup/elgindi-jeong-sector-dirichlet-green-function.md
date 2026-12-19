# Elgindi–Jeong sector Dirichlet Green functions

Fix $0<\beta<1/2$. With the Laplacian convention $\Delta\Psi=f$, the [Dirichlet Green's function](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md) on the [sector](elgindi-jeong-sector.md) $\Omega_\beta$ is

$$
G_\beta(z,w)
=
\frac{1}{2\pi}
\log
\left(
\frac{|z^{1/\beta}-w^{1/\beta}|}
{|\overline{z^{1/\beta}}-w^{1/\beta}|}
\right),
\qquad z,w\in\Omega_\beta,\quad z\ne w.
$$

For $R>0$, the Dirichlet Green's function on $\Omega_\beta\cap\{r<R\}$ is

$$
G_\beta^R(z,w)
=
\frac{1}{2\pi}
\log
\left(
\frac{|z^{1/\beta}-w^{1/\beta}|}
{|\overline{z^{1/\beta}}-w^{1/\beta}|}
\cdot
\frac{|R^{2/\beta}-z^{1/\beta}w^{1/\beta}|}
{|R^{2/\beta}-\overline{z^{1/\beta}}w^{1/\beta}|}
\right),
$$

for distinct $z,w$ in the truncated sector, where $z,w\in\mathbb C$ and the powers $z^{1/\beta}$ and the bar are as in the [Elgindi–Jeong complex-power convention](elgindi-jeong-complex-power-convention.md).

## Depends on

- [Elgindi–Jeong sector](elgindi-jeong-sector.md)
- [Elgindi–Jeong complex-power convention](elgindi-jeong-complex-power-convention.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)

## Proof depends on

- [Elgindi–Jeong sector](elgindi-jeong-sector.md)
- [Elgindi–Jeong complex-power convention](elgindi-jeong-complex-power-convention.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)

## Expansion

- Prove that $z\mapsto z^{1/\beta}$ maps $\Omega_\beta$ conformally onto the upper half-plane (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that $z\mapsto z^{1/\beta}$ maps $\Omega_\beta\cap\{|z|<R\}$ onto the upper half-disc of radius $R^{1/\beta}$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that for fixed $w\in\Omega_\beta$, $G_\beta(\cdot,w)$ is harmonic on $\Omega_\beta\setminus\{w\}$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that for fixed $w\in\Omega_\beta\cap\{|w|<R\}$, $G_\beta^R(\cdot,w)$ is harmonic on the truncated sector away from $w$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that each displayed kernel differs from $(2\pi)^{-1}\log|z-w|$ by a harmonic function near $z=w$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that $G_\beta(z,w)=0$ when $z$ lies on either boundary ray of $\Omega_\beta$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).
- Prove that $G_\beta^R(z,w)=0$ when $z$ lies on the boundary of $\Omega_\beta\cap\{|z|<R\}$ (not covered in Elgindi and Jeong, 2020, Section 3.1, Green-function lemma).

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5)): Section 3.1, Green-function lemma; the printed $R^2$ factor corresponds to a transformed radius, while $R^{2/\beta}$ is the factor for $\Omega_\beta\cap\{r<R\}$.
