# Elgindi–Jeong sector Dirichlet Green functions

**Lemma (Green's function formulas).** Fix $0<\beta<1/2$. With the Laplacian convention $\Delta\Psi=f$, the source gives the Dirichlet Green's function on $\Omega_\beta$ as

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

For $R>0$, it gives the Dirichlet Green's function on $\Omega_\beta\cap\{r<R\}$ as

$$
G_\beta^R(z,w)
=
\frac{1}{2\pi}
\log
\left(
\frac{|z^{1/\beta}-w^{1/\beta}|}
{|\overline{z^{1/\beta}}-w^{1/\beta}|}
\cdot
\frac{|R^2-z^{1/\beta}w^{1/\beta}|}
{|R^2-\overline{z^{1/\beta}}w^{1/\beta}|}
\right),
$$

for distinct $z,w$ in the truncated sector. Here $z,w$ are complex coordinates, and powers and conjugation use the linked conventions.

## Depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)

## Proof depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)

The Green's function lemma in Section 3.1 states the formulas without a proof.

## Expansion

Establish the Dirichlet Green-function properties of the displayed kernels; the source passage states the formulas without a proof. Resolve the radius convention in the truncated formula: the stated domain uses $r<R$, while the correction factor uses $R^2$ together with $z^{1/\beta}$ and $w^{1/\beta}$.

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5), Section 3.1, Green's function lemma).
