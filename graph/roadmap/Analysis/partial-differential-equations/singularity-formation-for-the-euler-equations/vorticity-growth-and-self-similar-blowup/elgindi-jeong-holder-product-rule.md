# Elgindi–Jeong Hölder product rule

Let $D$ be a subset of the plane, and fix $0<\alpha\le1$. Let $f\in C^\alpha(\overline D)$ be Hölder continuous of exponent $\alpha$ with $f(0)=0$, and let $h\in\mathring C^\alpha(\overline D)$. Then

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

- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)

## Proof depends on

- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)

## Expansion

- Prove that $\|fh\|_{L^\infty(\overline D)}\le\|f\|_{L^\infty(\overline D)}\|h\|_{L^\infty(\overline D)}$ (stated without proof in Elgindi and Jeong, 2020, Section 2, proof of the Product rule lemma).
- Prove that for distinct $x,x'\in\overline D$ with $x'\ne0$, $\frac{f(x)h(x)-f(x')h(x')}{|x-x'|^\alpha} = h(x)\frac{f(x)-f(x')}{|x-x'|^\alpha} + \frac{f(x')}{|x'|^\alpha} \left( \frac{|x|^\alpha h(x)-|x'|^\alpha h(x')}{|x-x'|^\alpha} + \frac{|x'|^\alpha-|x|^\alpha}{|x-x'|^\alpha}h(x) \right)$ (stated without proof in Elgindi and Jeong, 2020, Section 2, proof of the Product rule lemma).
- Prove that $|f(x')|/|x'|^\alpha\le\|f\|_{C_*^\alpha(\overline D)}$ for $x'\ne0$, using $f(0)=0$ (not covered in Elgindi and Jeong, 2020, Section 2, proof of the Product rule lemma).
- Prove that $\bigl||x|^\alpha-|x'|^\alpha\bigr|\le|x-x'|^\alpha$ for $0<\alpha\le1$ (not covered in Elgindi and Jeong, 2020, Section 2, proof of the Product rule lemma).
- Prove that for $x\in\overline D\setminus\{0\}$, $|f(x)h(x)-f(0)h(0)|/|x|^\alpha\le\|h\|_{L^\infty(\overline D)}\|f\|_{C_*^\alpha(\overline D)}$ (not covered in Elgindi and Jeong, 2020, Section 2, proof of the Product rule lemma).

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5)): Section 2, Product rule lemma and its proof.
