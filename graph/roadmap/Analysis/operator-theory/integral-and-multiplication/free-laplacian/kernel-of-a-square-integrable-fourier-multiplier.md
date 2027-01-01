# Convolution kernel of a square-integrable Fourier symbol

Let $m\in L^2(\mathbb R^n)$, with $n\ge1$, and write $\check m$ for its inverse unitary Fourier transform in angular frequency. For $u$ in the $L^2$ domain of the multiplier $T_m$, the output has the representative

$$
x\longmapsto (2\pi)^{-n/2}\int_{\mathbb R^n}\check m(x-y)u(y)\,dy.
$$

This representative is continuous and tends to zero as $|x|\to\infty$.

## Depends on

- [Angular-frequency Fourier transform in square mean](../../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md)
- [Fourier multiplier on its maximal $L^2$ domain](fourier-multiplier-on-its-maximal-domain.md)
- [Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md)

## Proof depends on

- [Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md)

- [L¹ ∩ L² agreement for the Fourier transform in arbitrary dimension](../../../function-spaces/fourier-sobolev-spaces/l1-cap-l2-agreement-in-arbitrary-dimension.md)

## Expansion

- The convolution formula $\widehat{fg}=(2\pi)^{-n/2}\widehat f\ast\widehat g$ for $f,g\in L^2(\mathbb R^n)$, with $fg\in L^1(\mathbb R^n)$ (Teschl, 2014, §7.1, Corollary 7.10, p. 192).
- The reflection identity $\check g(x)=\widehat g(-x)$ for $g\in L^2(\mathbb R^n)$ and almost every $x\in\mathbb R^n$ (used without proof in Teschl, 2014, §7.3, proof of Lemma 7.18, p. 199).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, (7.35)–(7.36) and Lemma 7.18, pp. 198–199; §7.1, p. 190 (the space of continuous functions vanishing at infinity).
- Read in the author-hosted copy of the second edition, https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917); step locators follow its printed page numbers.
