# Disconnected-component overlap bound and Cheeger instability

Phase-retrieval instability in infinite dimensions arises from disconnected measurement components: flipping the relative phase between components $f_1, f_2$ changes $|\mathcal{A} f|$ by at most $2\||\mathcal{A} f_1| \wedge |\mathcal{A} f_2|\|$, and for Gaussian Gabor phase retrieval local stability is bounded reciprocally by the spectrogram $p$-Cheeger constant $h_p(f)$.

1. **Pointwise and $L^2$ overlap inequality.** Let $\mathcal{A} \colon \mathcal{H} \to L^2(\Omega, \mu)$ be a bounded linear operator on a Hilbert space $\mathcal{H}$. For all $u, v \in \mathbb{C}$, the elementary inequality

$$
\bigl| |u + v| - |u - v| \bigr| \le 2 \min(|u|, |v|)
$$

holds (from $||u+v| - |u-v|| = 4|\operatorname{Re}(u\bar{v})| / (|u+v| + |u-v|)$ and $|u+v| + |u-v| \ge 2\max(|u|, |v|)$ whenever $|u| + |v| > 0$, and trivially when $u = v = 0$). Hence for any decomposition $f_+ = f_1 + f_2$ and $f_- = f_1 - f_2$ in $\mathcal{H}$,

$$
\bigl\| |\mathcal{A} f_+| - |\mathcal{A} f_-| \bigr\|_{L^2(\Omega, \mu)} \le 2\,\bigl\| \min(|\mathcal{A} f_1|, |\mathcal{A} f_2|) \bigr\|_{L^2(\Omega, \mu)}.
$$

2. **Cheeger stability theorem for Gaussian Gabor phase retrieval (Grohs–Rathmair).** Let $\varphi(t) = e^{-\pi t^2}$, let $p \in [1, 2)$, and let $q \in (2p / (2 - p), \infty]$. Define the $p$-Cheeger constant of $f \in M^{p,p}(\mathbb{R})$, $f \ne 0$, by

$$
h_p(f) = \inf \left\{ \frac{\|V_\varphi f\|_{L^p(\partial C)}^p}{\|V_\varphi f\|_{L^p(C)}^p} : C \subset \mathbb{R}^2 \text{ open and nonempty with smooth } \partial C,\ \int_C |V_\varphi f|^p \le \frac{1}{2} \int_{\mathbb{R}^2} |V_\varphi f|^p \right\},
$$

and for $F \in \mathcal{S}'(\mathbb{R}^2)$ define the weighted Sobolev measurement norm $\|F\|_{\mathcal{D}_{p,q}^{1,6}} = \|F\|_{L^p} + \|F\|_{L^q} + \|\nabla F\|_{L^p} + \|(|x| + |\omega|)^6 F\|_{L^q}$. If $f \in M^{p,p}(\mathbb{R}) \cap M^{\infty,\infty}(\mathbb{R})$ is not $0$ and is centered (meaning $|V_\varphi f|$ attains its maximum at $(0, 0)$), then there exists a constant $c > 0$, depending only on $p$, $q$, and $\|f\|_{M^{p,p}} / \|f\|_{M^{\infty,\infty}}$, such that for every $g \in M^{p,p}(\mathbb{R})$,

$$
\inf_{\theta \in \mathbb{R}} \|f - e^{i\theta} g\|_{M^{p,p}(\mathbb{R})} \le c\,\bigl(1 + h_p(f)^{-1}\bigr)\,\bigl\| |V_\varphi f| - |V_\varphi g| \bigr\|_{\mathcal{D}_{p,q}^{1,6}}.
$$

## Expansion

Decomposing Grohs and Rathmair's Cheeger stability bound into elementary steps requires: (i) the weighted $L^p$ Poincaré inequality on $\mathbb{R}^2$ with conformal weight $|V_\varphi f|^p$, bounding the reciprocal Poincaré constant by $2 h_p(f)^{-1}$ via the coarea formula; (ii) Cauchy–Riemann phase-gradient identities on the Bargmann–Fock lift $F(z) = e^{\frac{\pi}{2}|z|^2 - \pi i x\omega} V_\varphi f(x, -\omega)$ relating $\nabla \arg(F/G)$ to $\nabla \log(|F|/|G|)$; (iii) controlling zeros and small-modulus regions of $|V_\varphi f|$ using Jensen-type entire-function estimates and the polynomial weight $(|x| + |\omega|)^6$; and (iv) integrating the phase-difference bound into the modulation-space quotient distance $d_{M^{p,p}}(f, g)$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Modulation spaces](../modulation-spaces-and-uncertainty/modulation-spaces.md)

## Proof depends on

- [Exact phase separation and equality in the two-component overlap bound](exact-phase-separation-and-equality-in-the-two-component-overlap-bound.md), for clause 1
- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Modulation spaces](../modulation-spaces-and-uncertainty/modulation-spaces.md)

## Sources

- R. Alaifari, I. Daubechies, P. Grohs, and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, §2–§3, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7).
- P. Grohs and M. Rathmair, *Stable Gabor phase retrieval and spectral clustering*, Comm. Pure Appl. Math. 72 (2019), 981–1043, Definition 2.8 and Theorem 2.9, [doi:10.1002/cpa.21799](https://doi.org/10.1002/cpa.21799).
- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, §2, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
