# Global uniqueness of continuous Gaussian Gabor phase retrieval

For the Gaussian window $g(t) = e^{-\pi \|t\|^2}$ (or any window whose ambiguity function is nonzero almost everywhere on $\mathbb{R}^{2d}$), the full spectrogram $|V_g f|$ on $\mathbb{R}^{2d}$ uniquely determines every signal $f \in L^2(\mathbb{R}^d)$ up to a global unimodular phase factor.

Let $d \ge 1$, let $g \in L^2(\mathbb{R}^d)$ be a window whose radar ambiguity function $A(g, g)(x, \omega)$ is nonzero for almost every $(x, \omega) \in \mathbb{R}^{2d}$ (in particular, the Gaussian window $g(t) = e^{-\pi \|t\|^2}$, which satisfies $A(g, g) \ne 0$ everywhere). If $f, h \in L^2(\mathbb{R}^d)$ satisfy

$$
|V_g f(x, \omega)| = |V_g h(x, \omega)| \qquad \text{for all } (x, \omega) \in \mathbb{R}^{2d},
$$

then there exists $\theta \in \mathbb{R}$ such that $f = e^{i\theta} h$ in $L^2(\mathbb{R}^d)$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)

## Proof depends on

- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

- Compute the ambiguity function of the Gaussian window on $\mathbb{R}^{2d}$, $A(g, g)(x, \omega) = 2^{-d/2} e^{-\frac{\pi}{2}(\|x\|^2 + \|\omega\|^2)}$ (derived, not stated in the sources; Grohs and Rathmair's Lemma A.5 treats $d = 1$ in another convention, up to a positive constant $c$).

## Sources

- P. Grohs and M. Rathmair, *Stable Gabor phase retrieval and spectral clustering*, Comm. Pure Appl. Math. 72 (2019), 981–1043, §2.1, Theorem 2.3; Appendix A, Remark A.4 and Lemma A.5, [doi:10.1002/cpa.21799](https://doi.org/10.1002/cpa.21799).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, §4.3.4, Theorem 4.27 (numbering of arXiv:1901.07911v2), [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).
- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, §2, Proposition 2.1, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
