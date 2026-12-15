# Elgindi–Jeong Hölder product rule

**Lemma (Product rule).** Let $D$ be a subset of the plane, and fix $0<\alpha\le1$. Let $f\in C^\alpha(\overline D)$ be [Hölder continuous](../holder.md) of exponent $\alpha$ with $f(0)=0$, and let $h\in\mathring C^\alpha(\overline D)$. Then

$$
\|fh\|_{C^\alpha(\overline D)}
\le
C\|h\|_{\mathring C^\alpha(\overline D)}
\|f\|_{C^\alpha(\overline D)},
$$

where $C$ is independent of $f$ and $h$.

Here the ordinary Hölder norm is defined by

$$
\|f\|_{C^\alpha(\overline D)}
=
\|f\|_{L^\infty(\overline D)}
+
\|f\|_{C_*^\alpha(\overline D)},
$$

where $C_*^\alpha$ is the Hölder seminorm of the [scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md).

## Depends on

- [Hölder continuity](../holder.md)
- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)

## Proof depends on

- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5), Section 2, Product rule lemma and its proof).
