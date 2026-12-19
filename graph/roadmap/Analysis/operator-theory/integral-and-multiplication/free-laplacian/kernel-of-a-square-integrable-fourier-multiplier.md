# Convolution kernel of a square-integrable Fourier symbol

Let $m\in L^2(\mathbb R^n)$, with $n\ge1$, and write $\check m$ for its inverse unitary Fourier transform in angular frequency. For $u$ in the $L^2$ domain of the multiplier $T_m$, the output has the representative

$$
x\longmapsto (2\pi)^{-n/2}\int_{\mathbb R^n}\check m(x-y)u(y)\,dy.
$$

This representative is continuous and tends to zero as $|x|\to\infty$.

## Depends on

- [Fourier multiplier on its maximal $L^2$ domain](fourier-multiplier-on-its-maximal-domain.md)
- [Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md)

## Proof depends on

- [Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md)

## Expansion

- Prove that for $f,g\in L^2(\mathbb R^n)$ the Fourier transform of $fg\in L^1(\mathbb R^n)$ is $(2\pi)^{-n/2}\widehat f\ast\widehat g$ (Teschl, 2014, §7.1, Corollary 7.10, p. 192).
- Prove that for $h\in L^1(\mathbb R^n)\cap L^2(\mathbb R^n)$ the unitary Fourier transform of $h$ agrees almost everywhere with $\xi\mapsto(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ix\cdot\xi}h(x)\,dx$ (Teschl, 2014, §7.1, Lemma 7.6, p. 190).
- Prove that for $g\in L^2(\mathbb R^n)$ the unitary inverse Fourier transform satisfies $\check g(x)=\widehat g(-x)$ for almost every $x$ (used without proof in Teschl, 2014, §7.3, proof of Lemma 7.18, p. 199).
- Prove that for $u\in L^2(\mathbb R^n)$ the convolution $x\mapsto\int_{\mathbb R^n}\check m(x-y)u(y)\,dy$ is continuous and tends to $0$ as $|x|\to\infty$ ([Convolution of two square-integrable functions is continuous and vanishes at infinity](../../../harmonic-analysis/fourier-transform/continuous-and-tendsto-cocompact-convolu.md)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, (7.35)–(7.36) and Lemma 7.18, pp. 198–199; §7.1, p. 190 (the space of continuous functions vanishing at infinity).
- Read in the author-hosted copy of the second edition, https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917); step locators follow its printed page numbers.
