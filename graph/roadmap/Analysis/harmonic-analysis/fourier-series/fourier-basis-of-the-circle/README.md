# Fourier basis of the circle

With Haar probability on $G=\mathbb R/T\mathbb Z$ for $T>0$, the classes of $x\mapsto\exp(2\pi i nx/T)$, $n\in\mathbb Z$, form an orthonormal basis of the complex space $L^2(G)$.

## Idea

A single integral picks out one frequency: a character paired with itself has integral one, while its pairing with any other character vanishes. Completeness says that these frequency directions together exhaust $L^2$ in norm.

## Statements

- [Fourier Hilbert basis on a circle](basis.md)
- [Normalized Haar measure on the additive circle](normalized-haar.md)
- [The exponential characters as Lebesgue-space elements](character-class.md)
- [Orthonormality of the circle characters](orthonormal.md)
- [Fourier coefficient on the additive circle](coefficient.md)
- [Coordinates in the circle Fourier basis](coordinates.md)

## Sources

- The mathlib Community, [`fourierBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L409), for the stated formulation.
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
