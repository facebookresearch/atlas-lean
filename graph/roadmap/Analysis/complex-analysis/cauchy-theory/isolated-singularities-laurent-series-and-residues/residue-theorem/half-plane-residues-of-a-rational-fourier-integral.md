# Half-plane residues of a rational Fourier integral

Let $r=P/Q$ for complex polynomials with $\deg P<\deg Q$ and no real zeros of $Q$. At a real frequency $k\ne0$ put $F_k(z)=e^{-ikz}r(z)$. With the negative Fourier phase, the improper integral is determined by the zeros of $Q$ in just one half-plane:

$$\frac{1}{2\pi}\int_{-\infty}^{\infty}F_k(x)\,dx=
\begin{cases}
-i\displaystyle\sum_{Q(z)=0,\ \operatorname{Im}z<0}\operatorname{Res}_{z}F_k,&k>0,\\[3pt]
+i\displaystyle\sum_{Q(z)=0,\ \operatorname{Im}z>0}\operatorname{Res}_{z}F_k,&k<0.
\end{cases}$$

Each sum ranges over the distinct zeros of $Q$ in that half-plane, each taken once whatever its multiplicity; at a zero that $P$ cancels completely, $F_k$ extends holomorphically and its residue there is $0$. The integral means the sum of the two convergent half-line integrals, not necessarily an absolutely convergent Lebesgue integral.

## Depends on

- [Residue of a function at a point](residue.md): each term is the residue of the exponential times the rational function at a zero of $Q$; where $F_k$ extends holomorphically, the residue is $0$.

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): follow the real diameter from left to right. Closing below gives a clockwise contour; closing above gives a counterclockwise contour.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on the appropriate semicircle of radius $R$, the angular integrand is bounded in modulus by $C e^{-|k|R\sin\theta}$ for $0\le\theta\le\pi$, since $R|r(z)|$ is bounded for large $R$. This bound tends to zero off the endpoints and is dominated by a constant.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of $e^{-ikx}r(x)$ on each finite tail interval. The boundary term at infinity vanishes, and $\frac{dr}{dx}=O(|x|^{-2})$ is absolutely integrable on either tail. Thus each improper half-line integral exists separately.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, “Using complex variables,” Example 5.2.B.1 and the paragraph immediately following, pp. 193–194. The example gives the normalization and the choice of half-plane; the following paragraph explicitly extends the argument to proper rational functions without real poles. The two sums spell out that extension rather than the numerical evaluation of the preceding special case.
