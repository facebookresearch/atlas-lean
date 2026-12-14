# Elgindi–Jeong Hölder product rule

**Lemma (Product rule).** Fix $0<\beta<1/2$ and $0<\alpha\le1$. Let $f\in C^\alpha(\overline{\Omega_\beta})$ (see [Hölder continuity](../holder.md)) satisfy $f(0)=0$, and let $h\in\mathring C^\alpha(\overline{\Omega_\beta})$. Then

$$
\|fh\|_{C^\alpha(\overline{\Omega_\beta})}
\le
C\|h\|_{\mathring C^\alpha(\overline{\Omega_\beta})}
\|f\|_{C^\alpha(\overline{\Omega_\beta})},
$$

where $C$ is independent of $f$ and $h$.

## Depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)
- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)

## Proof depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)
- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)
- Section 2, Product rule proof: the $L^\infty$ product estimate.
- Section 2, Product rule proof: the displayed difference-quotient decomposition and the control of $f(x')/|x'|^\alpha$ using $f(0)=0$.

## Expansion

Resolve the closure-value convention in the scale-invariant Hölder definition. Isolate the radial-power increment bound used in the source's difference-quotient estimate, and the treatment of pairs containing the origin in that decomposition.

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5), Section 2, Product rule lemma and its proof).
