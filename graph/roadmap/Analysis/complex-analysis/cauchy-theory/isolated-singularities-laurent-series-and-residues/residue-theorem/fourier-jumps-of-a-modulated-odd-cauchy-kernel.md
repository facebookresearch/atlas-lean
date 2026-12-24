# Fourier jumps of an odd Cauchy kernel under sine and cosine modulation

For $a>0$ let $h(x)=x/(x^2+a^2)$ and set $H(k)=-\tfrac i2\operatorname{sgn}(k)e^{-a|k|}$, with $\operatorname{sgn}(0)=0$. Use the angular Fourier integral with forward factor $1/(2\pi)$ and phase $e^{-ikx}$. The symmetric improper transforms, taken over $[-R,R]$ as $R\to\infty$, are given at **every** real $k$ by

$$
\widehat h(k)=H(k),\quad
\widehat{h\cos(\beta\cdot)}(k)=\tfrac12[H(k-\beta)+H(k+\beta)],\quad
\widehat{h\sin(\beta\cdot)}(k)=\tfrac1{2i}[H(k-\beta)-H(k+\beta)],\qquad \beta>0.
$$

The two separate one-sided improper integrals exist for the first transform precisely when $k\ne0$, and for either modulated transform precisely when $k\notin\{-\beta,\beta\}$. At each exceptional frequency the displayed value is the midpoint of the two one-sided limits of the displayed formula as the frequency tends to it from above and from below, not the sum of convergent one-sided integrals. These formulas also represent the $L^2$ transforms up to equality almost everywhere. Here the $L^2$ transform of $f\in L^2(\mathbb R)$ is $(2\pi)^{-1}\mathcal F f$, where $\mathcal F$ is the continuous extension to $L^2(\mathbb R)$ of $f\mapsto\int_{\mathbb R}f(x)e^{-ikx}\,dx$ on $L^1(\mathbb R)\cap L^2(\mathbb R)$.

## Depends on

- [Fourier integral at an inverse continuous character](../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the negative phase uses the inverse of the character $x\mapsto e^{ikx}$. Here its integrals on finite intervals are taken before passing to an improper limit; the total Lebesgue integral convention is not used for that limit.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the operator $\mathcal F$ on $L^2(\mathbb R)$; the $L^2$ transform above is $(2\pi)^{-1}\mathcal F$.

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- the residues $e^{ka}/2$ at $ia$ and $e^{-ka}/2$ at $-ia$ of $z\,e^{-ikz}/(z^2+a^2)$, used with the [residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md);
- Jordan's inequality $\sin\theta\ge 2\theta/\pi$ on $[0,\pi/2]$, and the vanishing of the half-circle integrals as $R\to\infty$;
- the symmetric improper transform $\widehat h(k)=H(k)$ at every real $k$;
- convergence of the one-sided integrals of $h(x)e^{-imx}$ for $m\ne0$, by integration by parts;
- divergence of the one-sided integrals of $h$ at frequency $0$;
- the reduction of the modulated transforms to $\widehat h$ at $k\mp\beta$;
- a sequence converging in $L^2$ has a subsequence converging almost everywhere (part of the Riesz–Fischer theorem).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=206), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The three transforms are posed as an exercise in the Problems to §§5.1–5.2, Problem 3(b,e,f), printed p. 196. For symmetric versus independent cutoffs of improper integrals see Appendix 5.1.B, pp. 183–184.

- A. Erdélyi (ed.), W. Magnus, F. Oberhettinger and F. G. Tricomi, *Tables of Integral Transforms*, Vol. I, McGraw–Hill (1954): §2.2(15), p. 65, for the unmodulated sine transform; §2.6(25), p. 81, for cosine modulation; §1.6(3), p. 19, for sine modulation. These entries give the displayed transforms away from exceptional frequencies after adjusting for parity and normalization.

The main result here concerns the exceptional-frequency values, one-sided convergence, midpoint values and the square-integrable transform. The main result is derived here.
