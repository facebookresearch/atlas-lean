# Binding thresholds for a planar rank-one attraction

Let $0\ne g\in C_c^\infty(\mathbb R^2;\mathbb C)$ be a momentum profile. In $L^2(\mathbb R^2,dp)$, with inner product linear in its second argument, consider the planar free Laplacian in momentum coordinates (unitary Fourier transform with phase $e^{-ix\cdot p}$) with the attractive perturbation

$$
 (H_\lambda u)(p)=|p|^2u(p)-\lambda g(p)\langle g,u\rangle,\quad D(H_\lambda)=\{u\in L^2:|p|^2u\in L^2\},\quad\lambda\ge0.
$$

Define $f(s)=\tfrac12\int_{S^1}|g(\sqrt s\,\omega)|^2\,d\omega$ for $s\ge0$, using ordinary arclength, $I(E)=\int_0^\infty f(s)/(s+E)\,ds$ for $E>0$, and $\lambda_c=1/I(0+)$ with $1/\infty=0$. There is negative spectrum exactly for $\lambda>\lambda_c$; it consists of a single simple eigenvalue $-E$, with $I(E)=1/\lambda$. Its approach to zero is as follows:

1. **Nonzero value at the origin.** If $g(0)\ne0$, put $A=\pi|g(0)|^2$, $C=\int_0^\infty [f(s)-A\mathbf1_{(0,1)}(s)]\,ds/s$, and $e_0=\exp((C-1/\lambda)/A)$. Then $\lambda_c=0$ and $E=e_0[1+O_g(e_0(1+|\log e_0|))]$ as $\lambda\downarrow0$. In particular the prefactor of $e^{-1/(A\lambda)}$ is $e^{C/A}$, for the specified cutoff at $s=1$.
2. **Nonzero linear term.** If $g(0)=0$ and $\nabla g(0)\ne0$, then $\lambda_c>0$. Set $h=1/\lambda_c-1/\lambda$ and $B=(\pi/2)(|\partial_1 g(0)|^2+|\partial_2 g(0)|^2)$. As $\lambda\downarrow\lambda_c$ from above, $h=B E\log(1/E)+O_g(E)$, so $E\sim h/[B\log(1/h)]$. At $\lambda_c$ there is no zero eigenvector.
3. **Vanishing value and gradient.** If $g(0)=0$ and $\nabla g(0)=0$, then $\lambda_c>0$. Put $D=\int_0^\infty f(s)\,ds/s^2$. One has $0<D<\infty$ and $E=h/D+O_g(h^2(1+|\log h|))$ as $\lambda\downarrow\lambda_c$ from above. At $\lambda_c$, zero **is** a simple eigenvalue, with momentum eigenfunction $g(p)/|p|^2$ up to scalar multiple. This includes profiles vanishing on a neighborhood of zero.

The remainders are uniform over sufficiently small positive $E$ (or the indicated coupling range) for the fixed profile; no uniformity through a change of vanishing order is asserted.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](../../spectral-theory/spectrum-of-rank-one-operators/spectrum-rank-one.md)

## Proof depends on

- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- Polar coordinates in the momentum plane, with radial variable $s=|p|^2$.
- Taylor expansion of the circular average of a smooth profile at the origin.
- Inversion of a rank-one perturbation of an invertible operator.
- Logarithmic asymptotics of a Stieltjes integral at its lower endpoint.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.3, (7.31)–(7.34), printed p. 198, for the free operator, its Fourier domain and free spectral measure; and §6.1, Problem 6.4, printed p. 160, for the rank-one perturbation of a self-adjoint operator.

The main result is derived here.
