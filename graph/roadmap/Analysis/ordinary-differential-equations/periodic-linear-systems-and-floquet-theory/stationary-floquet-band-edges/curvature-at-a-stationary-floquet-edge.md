# Curvature at a stationary Floquet edge

Suppose $E\in\mathbb R$, $\Delta(E)=\pm1$ and $\dot\Delta(E)=0$. With $s=s(E,x)$ and $c=c(E,x)$, the curvature is given by

$$\Delta(E)\ddot\Delta(E)=\left(\int_0^\ell sc\,r\,dx\right)^2-\left(\int_0^\ell s^2r\,dx\right)\left(\int_0^\ell c^2r\,dx\right)<0.$$

The sign is strict for either edge value: the second derivative is negative at a stationary $+1$ and positive at a stationary $-1$.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Stationary edge test for the monodromy](stationary-edge-test-for-the-monodromy.md)
- [Two integral formulas for the discriminant slope](two-integral-formulas-for-the-discriminant-slope.md)
- [Spectral derivative in the endpoint Wronskian](spectral-derivative-in-the-endpoint-wronskian.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiate in $E$ over a fixed period, with bounded parameter derivatives on compact parameter intervals and $r$ continuous; no $x$ derivative of $r$ is needed.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Cauchy schwarz](../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/cauchy-schwarz.md): with $r(x)\,dx$ normalized to a probability measure on $[0,\ell]$, equality requires $s$ and $c$ to be proportional almost everywhere.

## Expansion

Attach the endpoint derivatives obtained by applying (5.124) to the canonical solutions $s,c$ at $M(E)=\pm I$: see (5.126) and the following displays on p. 179. Use the second, division-free form of (5.123), then rule out equality in weighted Cauchy–Schwarz by the independent initial data. The normalized-mode formula (5.125) assumes $s(E,\ell)\ne0$ and is not used at this edge.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=190), AMS Graduate Studies in Mathematics 140, §5.6, Lemma 5.32, pp. 178–179, the differentiated second formula of (5.123), (5.126) and the final weighted Cauchy–Schwarz calculation.
- Mathlib’s [equality criterion for Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L749 "norm_inner_eq_norm_iff") is the inner-product comparison, not the band-edge identity.
