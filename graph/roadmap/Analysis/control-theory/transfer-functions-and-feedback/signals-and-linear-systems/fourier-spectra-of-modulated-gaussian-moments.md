# Fourier spectra of modulated Gaussian moments

Use the angular-frequency convention $\widehat f(k)=(2\pi)^{-1}\int_{\mathbb R} f(x)e^{-ikx}\,dx$. For $\alpha>0$ let $g(x)=e^{-\alpha x^2/2}$ and set

$$
G(k)=\frac{e^{-k^2/(2\alpha)}}{\sqrt{2\pi\alpha}},\quad L(k)=-\frac{ik}{\alpha}G(k),\quad M(k)=\left(\frac1\alpha-\frac{k^2}{\alpha^2}\right)G(k).
$$

Then $\widehat{xg}(k)=L(k)$ and $\widehat{x^2g}(k)=M(k)$. For every real $\beta$, write $G_\pm=G(k\pm\beta)$ and $L_\pm=L(k\pm\beta)$. The four modulated spectra are

$$
\begin{aligned}
\widehat{g\cos(\beta\,\cdot)}(k)&=(G_-+G_+)/2,&
\widehat{g\sin(\beta\,\cdot)}(k)&=(G_--G_+)/(2i),\\
\widehat{xg\cos(\beta\,\cdot)}(k)&=(L_-+L_+)/2,&
\widehat{xg\sin(\beta\,\cdot)}(k)&=(L_--L_+)/(2i).
\end{aligned}
$$

## Proof depends on

- [Angular and hertz Fourier transforms agree](fourier-angular-eq.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Modulation rule for the Fourier transform](fourier-modulation.md)

## Expansion

A good expansion links:

- [Integrability of Gaussian moments of bounded data](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md), for the integrability of $xg$ and $x^2g$.
- A page for the Gaussian transform in this normalization, $\widehat g=G$ (Ivrii, Example 5.2.3, printed pp. 187–188 (not read; unverified)).
- A page for the rule $\widehat{xf}=i(\widehat f)'$ in this normalization, for integrable $f$ with $xf$ integrable (Ivrii, Theorem 5.2.3(iv), printed p. 185 (not read; unverified)).
- A page for the modulation rule in this normalization, $\widehat{e^{i\beta x}f}(k)=\widehat f(k-\beta)$ for integrable $f$ and real $\beta$ (Ivrii, Theorem 5.2.3(ii), printed p. 185 (not read; unverified)).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=206), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §§5.1–5.2, for the setting and conventions used here: computing the transforms of the six weighted or modulated Gaussians is posed as an exercise in Problem 4(a)–(f), printed p. 196, and Definition 5.1.1(a), (5.1.9), printed p. 177, fixes the forward-transform normalization. The main result is derived here.
