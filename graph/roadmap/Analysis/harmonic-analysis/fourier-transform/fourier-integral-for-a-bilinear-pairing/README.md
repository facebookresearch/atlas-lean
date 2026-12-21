# Fourier integral for a bilinear pairing

Let $K$ be a commutative ring, $V,W$ modules over $K$, and $μ$ a measure on $V$. Given a bilinear pairing $L:V×W→K$, an additive character $e$ of $K$ valued in the complex unit circle, and a function $f:V→E$ into a complex normed space, the Fourier integral at $w∈W$ is $∫_V e(-L(v,w))⋅f(v)\,dμ(v)$. This is the Bochner integral; Mathlib assigns it the value zero when the integrand is not integrable or the target space $E$ is not complete.

## Idea

The pairing turns the frequency parameter $w$ into a scalar for each input point. The character converts that scalar into a phase, so different frequencies weight the same function differently.

## Statements

- [The character-weighted Fourier integral](the-character-weighted-fourier-integral.md) (`VectorFourier.fourierIntegral`)

## In Mathlib

- [`FourierTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/Notation.lean#L34 "FourierTransform") — the type-dependent operation underlying Fourier transform notation (`Mathlib/Analysis/Fourier/Notation`).
