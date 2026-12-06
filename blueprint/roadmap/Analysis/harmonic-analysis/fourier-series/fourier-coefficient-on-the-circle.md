# Fourier coefficient on the circle

Let $T>0$, let $E$ be a normed complex vector space, and let
$f:\mathbb R/T\mathbb Z\to E$. The Fourier coefficient at $n\in\mathbb Z$
is the Bochner integral of $t\mapsto e^{-2\pi i n t/T}f(t)$ for Haar
measure of total mass one, with the Bochner integral's zero convention
when the integrand is not integrable or the target is not complete.

## Sources

- The mathlib Community, [fourierCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L288-L302).
