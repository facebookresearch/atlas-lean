# The character-weighted Fourier integral

Let $K$ be a commutative ring, $V,W$ modules over $K$, and $μ$ a measure on $V$. Given a bilinear pairing $L:V×W→K$, an additive character $e$ of $K$ valued in the complex unit circle, and a function $f:V→E$ into a complex normed space, the Fourier integral at $w∈W$ is $∫_V e(-L(v,w))⋅f(v)\,dμ(v)$. This is the Bochner integral; Mathlib assigns it the value zero when the integrand is not integrable or the target space $E$ is not complete.

Source: Mathlib, [`VectorFourier.fourierIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L81 "VectorFourier.fourierIntegral").
