# Peak spatial attenuation in a two-layer periodic string

Repeat two homogeneous string segments in space, with lengths $\ell_j>0$, wave speeds $c_j>0$ and tensions $p_j>0$ for $j=1,2$. On each segment $u_{tt}=c_j^2u_{xx}$; displacement $u$ and traction $p_j u_x$ are continuous across every join. Set $\tau_j=\ell_j/c_j$ (travel time) and $Z_j=p_j/c_j$ (impedance). At positive angular frequency $\omega$, let $M(\omega)$ advance the spatial state $(v,p_jv')$ of a time-harmonic solution $u=e^{-i\omega t}v(x)$ through one full cell; its eigenvalues are the multipliers. Write $\gamma(\omega)=\log\rho(M(\omega))$ for the attenuation exponent **per cell**, where $\rho$ denotes spectral radius. In a stop band, the smaller multiplier has modulus $e^{-\gamma}$; a stop band here means $\gamma>0$.

For every frequency,

$$
 0\le\gamma(\omega)\le |\log(Z_1/Z_2)|.
$$

If the impedances match, $\gamma$ is identically zero. Otherwise the upper bound holds with equality exactly when both $\omega\tau_1$ and $\omega\tau_2$ are odd multiples of $\pi/2$. With unequal impedances, for irrational $\tau_2/\tau_1$ the supremum equals the displayed bound but is never attained; with unequal impedances and a rational ratio $p/q$ in lowest terms, the maximum equals the bound if $p,q$ are both odd, and is strictly smaller otherwise.

In particular, for equal travel times $\tau_1=\tau_2=\tau$ and unequal impedances, put $\phi=\arcsin(2\sqrt{Z_1Z_2}/(Z_1+Z_2))$. The positive-frequency stop bands are precisely

$$
 \left(\frac{k\pi+\phi}{\tau},\frac{(k+1)\pi-\phi}{\tau}\right),\qquad k=0,1,2,\dots.
$$

The endpoints have zero exponential attenuation; no boundedness assertion for a repeated multiplier is needed.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Spectral radius formula in a complex Banach algebra](../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Proof depends on

- [Normal modes of a string with fixed ends](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md)
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md)

## Expansion

A good expansion links:

- The transfer matrix of one homogeneous segment in the state $(v,p_jv'/\omega)$ and the relation $D M D^{-1}=T_2T_1$ for $D=\operatorname{diag}(1,1/\omega)$, with $\det M=1$ (no page yet).
- The half-trace formula $\tfrac12\operatorname{tr}M=\cos\theta_1\cos\theta_2-h\sin\theta_1\sin\theta_2$, $h=\tfrac12(Z_1/Z_2+Z_2/Z_1)$ (no page yet).
- The exponent of a determinant-one $2\times2$ real matrix: $\gamma=\operatorname{arcosh}\max(1,|\tfrac12\operatorname{tr}M|)$ (no page yet).
- Kronecker's theorem that the fractional parts of $kr$ are dense in $[0,1]$ for irrational $r$ (no page yet).
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md)
- [Normal modes of a string with fixed ends](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.5, printed p. 71, for the one-interface wave equations, continuity of displacement and the matching of spatial derivatives up to a positive factor, which here is traction continuity. The main result is derived here.
