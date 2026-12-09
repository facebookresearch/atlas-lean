# Fourier transform of a Gaussian on a real inner product space

Let $V$ be a finite-dimensional real inner product space of dimension $d = \dim_{\mathbb{R}} V$ with its normalized Lebesgue measure, and let $b \in \mathbb{C}$ satisfy $\operatorname{Re}(b) > 0$. The Fourier transform of the complex Gaussian $v \mapsto e^{-b \|v\|^2}$ is again a Gaussian.

Under the unitary frequency normalization $\mathcal{F} f(w) = \int_V e^{-2\pi i \langle v, w \rangle} f(v)\,dv$, every $w \in V$ satisfies

$$
\mathcal{F}\bigl(v \mapsto e^{-b \|v\|^2}\bigr)(w) = \left(\frac{\pi}{b}\right)^{d/2} e^{-\pi^2 \|w\|^2 / b},
$$

where $(\pi/b)^{d/2}$ denotes the principal complex power, which is well-defined because $\operatorname{Re}(\pi/b) = \pi \operatorname{Re}(b) / |b|^2 > 0$.

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 1, §1.5, Lemma 1.5.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Appendix A, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
