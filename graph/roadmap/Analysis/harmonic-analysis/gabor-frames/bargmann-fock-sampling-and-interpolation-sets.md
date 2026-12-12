# Bargmann–Fock sampling and interpolation sets

Under the unitary Bargmann transform, a discrete phase-space set $\Gamma$ generates a Gaussian Gabor frame for $L^2(\mathbb{R})$ if and only if its complex conjugate image is a set of sampling for the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$, and a Gaussian Gabor Riesz sequence if and only if it is a set of interpolation.

Let $\Gamma \subset \mathbb{C}$ be a countable discrete set.

1. **Set of sampling.** $\Gamma$ is a **set of sampling** for $\mathcal{F}^2(\mathbb{C})$ if there exist constants $0 < A \le B < \infty$ such that every $F \in \mathcal{F}^2(\mathbb{C})$ satisfies

$$
A\,\|F\|_{\mathcal{F}^2}^2 \le \sum_{\gamma \in \Gamma} |F(\gamma)|^2\,e^{-\pi |\gamma|^2} \le B\,\|F\|_{\mathcal{F}^2}^2.
$$

2. **Set of interpolation.** $\Gamma$ is a **set of interpolation** for $\mathcal{F}^2(\mathbb{C})$ if for every sequence $c = (c_\gamma)_{\gamma \in \Gamma} \in \ell^2(\Gamma)$, there exists $F \in \mathcal{F}^2(\mathbb{C})$ satisfying $F(\gamma)\,e^{-\frac{\pi}{2}|\gamma|^2} = c_\gamma$ for all $\gamma \in \Gamma$.

Let $\phi(t) = 2^{1/4} e^{-\pi t^2}$ be the $L^2$-normalized Gaussian window, and for a discrete set $\Lambda \subset \mathbb{R}^2$ define $\tilde{\Lambda} = \{x - i\omega : (x, \omega) \in \Lambda\} \subset \mathbb{C}$. By the identity $|V_\phi f(x, -\omega)| = e^{-\frac{\pi}{2}|x + i\omega|^2} |(\mathcal{B} f)(x + i\omega)|$ and unitarity of $\mathcal{B}$, $\mathcal{G}(\phi, \Lambda)$ is a frame for $L^2(\mathbb{R})$ if and only if $\tilde{\Lambda}$ is a set of sampling for $\mathcal{F}^2(\mathbb{C})$, and $\mathcal{G}(\phi, \Lambda)$ is a Riesz sequence in $L^2(\mathbb{R})$ if and only if $\tilde{\Lambda}$ is a set of interpolation for $\mathcal{F}^2(\mathbb{C})$.

## Depends on

- [Countable frame in a Hilbert space](hilbert-space-frame.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Unitarity of the Bargmann transform](../time-frequency-representations/bargmann-transform-unitarity.md)

## Proof depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Unitarity of the Bargmann transform](../time-frequency-representations/bargmann-transform-unitarity.md)
- [Coherent state in the Fock space](../../complex-analysis/analytic-function-spaces/fock-space/fock-coherent.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, §2, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- Y. I. Lyubarskii, *Frames in the Bargmann space of entire functions*, Adv. Soviet Math. 11 (1992), 167–180, [doi:10.1090/advsov/011/08](https://doi.org/10.1090/advsov/011/08).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.5, Lemma 7.5.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
