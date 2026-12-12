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

## Depends on

- [Angular and hertz Fourier transforms agree](fourier-angular-eq.md): the angular variable $k$ corresponds to the hertz frequency $k/(2\pi)$; our forward transform has the additional factor $1/(2\pi)$.

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): apply the Gaussian formula in dimension one with quadratic coefficient $\alpha/2$, substitute the hertz frequency $k/(2\pi)$, and divide by $2\pi$. This gives $\widehat g=G$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the first two frequency derivatives can be taken under the integral since $|x|g(x)$ and $x^2g(x)$ are integrable. Thus $\widehat{xg}=iG^\prime$ and $\widehat{x^2g}=-G^{\prime\prime}$; differentiating the explicit Gaussian yields $L$ and $M$.
- [Modulation rule for the Fourier transform](fourier-modulation.md): multiplication by $e^{i\beta x}$ shifts $k$ to $k-\beta$, and multiplication by $e^{-i\beta x}$ shifts it to $k+\beta$. The common normalization does not change this identity. Taking the half-sum or the difference divided by $2i$, first for $g$ and then for $xg$, gives the four modulated spectra.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=206), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §§5.1–5.2. Computing the transforms of the six weighted or modulated Gaussians is posed as an exercise in Problem 4(a)–(f), printed p. 196. Definition 5.1.1(a), (5.1.9), printed p. 177, fixes the forward-transform normalization.
