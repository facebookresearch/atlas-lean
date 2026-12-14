# Elgindi–Jeong scale-invariant Hölder spaces

**Definition.** Let $D=\Omega_\beta$ with $0<\beta<1/2$, and let $0<\alpha\le1$. For $f\in C^0(D\setminus\{0\})$, the defining norm is

$$
\|f\|_{\mathring C^{0,\alpha}(\overline D)}
=
\|f\|_{\mathring C^\alpha(\overline D)}
:=
\sup_{x\in\overline D}|f(x)|
+
\sup_{\substack{x,x'\in\overline D\\x\ne x'}}
\frac{\bigl||x|^\alpha f(x)-|x'|^\alpha f(x')\bigr|}{|x-x'|^\alpha}.
$$

For a function $g$, the notation $C_*^\alpha$ denotes the Hölder seminorm appearing in this definition:

$$
\|g\|_{C_*^\alpha(\overline D)}
:=
\sup_{\substack{x,x'\in\overline D\\x\ne x'}}
\frac{|g(x)-g(x')|}{|x-x'|^\alpha}.
$$

For an integer $k\ge1$ and $f\in C^k(D\setminus\{0\})$, the higher norms are defined recursively by

$$
\|f\|_{\mathring C^{k,\alpha}(\overline D)}
:=
\|f\|_{\mathring C^{k-1,1}(\overline D)}
+
\bigl\||\cdot|^{k+\alpha}\nabla^k f\bigr\|_{C_*^\alpha(\overline D)}.
$$

Here $\nabla^k f$ is the vector of all derivatives $\partial_{x_{i_1}}\cdots\partial_{x_{i_k}}f$ with $i_1,\ldots,i_k\in\{1,2\}$. The corresponding spaces consist of functions with finite defining norm, and

$$
\mathring C^\infty(\overline D)
:=
\bigcap_{\substack{k\ge0\\0<\alpha\le1}}
\mathring C^{k,\alpha}(\overline D).
$$

## Depends on

- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)

## Proof depends on

None.

## Expansion

Resolve the convention for values on $\overline D$: Section 2 assumes regularity only on $D\setminus\{0\}$, but takes suprema over $\overline D$. The definition does not specify the origin value or the boundary extension used in these expressions.

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5), Section 2, definition of the scale-invariant Hölder spaces).
