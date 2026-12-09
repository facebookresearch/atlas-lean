# Odd functions have odd-degree Fourier weight

For every natural dimension `$n$`, let `$f : \{-1, 1\}^n \to \mathbb{R}$` be odd, that is, `$f(-x) = -f(x)$` for every `$x \in \{-1, 1\}^n$`. Then `$\hat f(S) = 0$` for every `$S \subseteq \{0, \dots, n-1\}$` with `$|S|$` even, and consequently

$$\mathrm{Stab}_{-\rho}[f] = -\mathrm{Stab}_\rho[f] \quad \text{for every real } \rho.$$

The cube is represented by functions `Fin n → Bool`, with `true` representing `$+1$` and `false` representing `$-1$`; thus `$-x$` complements every coordinate.

## Expansion

Statement prerequisites:

- [Fourier coefficient on the Boolean cube](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/bool-fourier-coeff.md)
- [Noise stability on the Boolean cube](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab.md)

Proof prerequisites:

- [Fourier formula for noise stability](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab-eq-sum.md)

## Sources

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>. Exercise 1.8(b)–(c) (an odd function equals its odd part, whose Fourier expansion has only odd-degree terms) and Exercise 2.36 ($\mathrm{Stab}_{-\rho}[f] = -\mathrm{Stab}_\rho[f]$ for odd $f$ and $\rho \in [-1, 1]$; for every real $\rho$ the identity follows from the Fourier formula for noise stability, as in the proof sketch), both established facts the book states for the reader to verify; the proof sketch above derives them from the Fourier expansion.
