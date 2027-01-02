# Fourier transform of a Gabor intensity slice of a compactly supported signal

Let $c>0$, set $I=[-c/2,c/2]$, and extend a complex-valued $f\in L^4(I)$ by zero to $\mathbb R$. For the Gaussian $\varphi(t)=e^{-\pi t^2}$, let $S_x(\omega)=|V_\varphi f(x,\omega)|^2$ for each $x\in\mathbb R$. With Fourier convention $\widehat S_x(\tau)=\int_{\mathbb R}S_x(\omega)e^{-2\pi i\omega\tau}\,d\omega$, its Fourier transform is given, for every $\tau\in\mathbb R$, by

$$
\widehat S_x(\tau)=\int_{I\cap(I+\tau)} f(t-\tau)\overline{f(t)}\,\varphi(t-\tau-x)\varphi(t-x)\,dt.
$$

Here $I+\tau=\{t+\tau:t\in I\}$, and the integral over an empty overlap is zero. In particular, $S_x$ is square-integrable and its Fourier transform is supported in $[-c,c]$.

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Proof depends on

None.

## Sources

- P. Grohs and L. Liehr, Injectivity of Gabor phase retrieval from lattice measurements, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, doi:10.1016/j.acha.2022.09.001, arXiv:2008.07238v4, Section 3.1, proof of Theorem 3.1, equation (5), pp. 10–11 of the arXiv version.
