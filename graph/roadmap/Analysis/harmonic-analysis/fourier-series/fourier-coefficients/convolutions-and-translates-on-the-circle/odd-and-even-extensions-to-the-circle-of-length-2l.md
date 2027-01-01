# Odd and even extensions from an interval to the circle of twice its length

Let $L>0$ and $f\in L^2(0,L;\mathbb C)$ for Lebesgue measure. Its *odd extension* $F_-$ and *even extension* $F_+$ are the $2L$-periodic functions on $\mathbb R$, defined almost everywhere, with $F_\pm(x)=f(x)$ and $F_\pm(-x)=\pm f(x)$ for $0<x<L$; they are elements of $L^2$ of the circle $\mathbb R/2L\mathbb Z$, and no values of $f$ at the endpoints are involved. Then:

1. $\int_{-L}^{L}|F_\pm(x)|^2\,dx=2\int_0^L|f(x)|^2\,dx$, and $f\mapsto F_\pm$ is linear.
2. For $n\ge1$ the odd extension of $x\mapsto\sin(n\pi x/L)$, and for $n\ge0$ the even extension of $x\mapsto\cos(n\pi x/L)$, agree almost everywhere with the same formulas on all of $\mathbb R$. In terms of the characters $e_n(x)=e^{in\pi x/L}$ of the circle of length $2L$,

    $$\sin(n\pi x/L)=\frac{e_n(x)-e_{-n}(x)}{2i},\qquad\cos(n\pi x/L)=\frac{e_n(x)+e_{-n}(x)}{2}.$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Complex sine](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): at real arguments.
- [Complex cosine](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): at real arguments.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $x\mapsto-x$, for the integral over $(-L,0)$ in item 1.
- [Complex sine on the real axis](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md) and [Complex cosine on the real axis](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md): the formulas of item 2 at real arguments.
- [The exponential characters as Lebesgue-space elements](../../fourier-basis-of-the-circle/character-class.md): with $T=2L$, $e_n(x)=\exp(2\pi inx/T)$ is $2L$-periodic.
- [Addition law for the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): $e_n(x+2L)=e_n(x)e^{2\pi in}=e_n(x)$, and $e_n(-x)=e_{-n}(x)$, which with the displayed formulas makes $\sin(n\pi x/L)$ odd and $\cos(n\pi x/L)$ even.
- $e^{2\pi in}=1$ for integers $n$ (plain text).

## Expansion

- Check the definitions of the odd and even continuations against [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§§4.5.2–4.5.3, printed pp. 158–160)][ivrii2021pde].

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§§4.5.2–4.5.3, printed pp. 158–160)][ivrii2021pde], for the even and odd periodic continuations. Items 1 and 2 are derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf
