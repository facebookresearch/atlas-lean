# Convolution operators with integrable kernels

A linear time-invariant filter with impulse response $h\in L^1(\mathbb R)$ takes a finite-energy input $u\in L^2(\mathbb R)$ to the finite-energy output $h*u$. The first result bounds the gain by $\|h\|_1$. The second describes the response at angular frequency $\omega$: the multiplier is the bounded continuous function $\widehat h(\omega)=\int_{\mathbb R}h(s)e^{-i\omega s}\,ds$.

- [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](young-s-inequality-for-l1-and-l2-convolution.md)
- [Angular Fourier multiplier of an integrable convolution kernel](angular-fourier-multiplier-of-an-integrable-convolution-kernel.md)

## Sources

- M. Vetterli, J. Kovačević and V. K. Goyal, [*Foundations of Signal Processing*](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=348), Cambridge University Press, 2014, free version 1.1, §4.3, Theorem 4.8 and the following paragraph, p. 357 (filter interpretation); §4.4.2, p. 363 (extension to $L^2$); §4.4.3, (4.62), p. 368 (direct calculation for two integrable functions), and (4.71a), p. 371 (normalization).
- B. K. Driver, *Analysis Tools with Applications*, Part I, UC San Diego, 9 June 2003, §11.1, Definition 11.9 and Proposition 11.12, p. 264 (not read; unverified) (existence and norm bound for $p=2$).
- M. Haase, *Lectures on Functional Calculus*, Kiel University, 19 March 2018, §§5.3–5.4, pp. 66–71, and §11.2, Theorem 11.3, (11.2), pp. 191–192 (symbol and $L^2$ identity).
- E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Clarendon Press, 1948, §2.1, (2.1.8)–(2.1.9), p. 51, Theorem 48, p. 69, and §3.13, Theorem 65 and the following paragraph, pp. 90–91 (not read; unverified).
