# Fourier jumps of an odd Cauchy kernel under sine and cosine modulation

For $a>0$ let $h(x)=x/(x^2+a^2)$ and set $H(k)=-\tfrac i2\operatorname{sgn}(k)e^{-a|k|}$, with $\operatorname{sgn}(0)=0$. Use the angular Fourier integral with forward factor $1/(2\pi)$ and phase $e^{-ikx}$. The symmetric improper transforms, taken over $[-R,R]$ as $R\to\infty$, are given at **every** real $k$ by

$$
\widehat h(k)=H(k),\quad
\widehat{h\cos(\beta\cdot)}(k)=\tfrac12[H(k-\beta)+H(k+\beta)],\quad
\widehat{h\sin(\beta\cdot)}(k)=\tfrac1{2i}[H(k-\beta)-H(k+\beta)],\qquad \beta>0.
$$

The two separate one-sided improper integrals exist for the first transform precisely when $k\ne0$, and for either modulated transform precisely when $k\notin\{-\beta,\beta\}$. At each exceptional frequency the displayed value is the midpoint of the two frequency limits, not the sum of convergent one-sided integrals. These formulas also represent the $L^2$ transforms up to equality almost everywhere.

## Depends on

- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the negative phase uses the inverse of the character $x\mapsto e^{ikx}$. Here its integrals on finite intervals are taken before passing to an improper limit; the total Lebesgue integral convention is not used for that limit.

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): for $k>0$ close the interval from $-R$ to $R$ in the lower half-plane, clockwise about $-ia$. The residue there is $e^{-ak}/2$. For $k<0$ close above, counterclockwise about $ia$, with residue $e^{ak}/2$. On the relevant semicircle the absolute angular integrand is bounded by $C e^{-|k|R\sin\theta}$ for $0\le\theta\le\pi$ once $R>2a$; it tends to zero except at the endpoints, so the arc integral vanishes by dominated convergence. Dividing the signed residue sum by $2\pi$ gives $H(k)$. At zero the symmetric integral vanishes by oddness.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $k\ne0$ integration by parts gives convergence on each tail separately since $h(x)\to0$ and $h^{\prime}(x)=O(|x|^{-2})$. At $k=0$ the primitive $\tfrac12\log(x^2+a^2)$ diverges at both ends. Expanding sine and cosine into two exponentials gives the shifted formulas on every finite symmetric interval. When $k=\pm\beta$, precisely one term is unmodulated with a nonzero coefficient and the other has convergent tails, so the logarithmic divergence persists in each one-sided integral. The odd jump of $H$ at zero has midpoint zero, whereas the other shifted term is continuous there.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): all three inputs are square integrable. Their symmetric truncations belong to $L^1\cap L^2$ and converge in $L^2$ to the inputs. Plancherel gives $L^2$ convergence of the transformed truncations; a subsequence converges almost everywhere to that limit. The pointwise symmetric limits already calculated must thus represent the $L^2$ transforms. The assigned values at the jumps do not follow from $L^2$ convergence alone.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=206), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The three transforms are posed as an exercise in the Problems to §§5.1–5.2, Problem 3(b,e,f), printed p. 196. The modulation rule is Theorem 5.2.3(ii), p. 185; Appendix 5.2.B, Example 5.2.B.1 and the paragraph after it, pp. 193–194, give the half-plane contour method. For symmetric versus independent cutoffs see Appendix 5.1.B, pp. 183–184. The exceptional-frequency and midpoint assertions are deductions for the stated improper integrals.
