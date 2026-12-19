# Imaginary-axis root exclusion for the two-delay glucose–insulin model

**Lemma.** Let $A,B,C,D,d_i$ be positive real constants and let $\tau_1,\tau_2>0$. Define the quasipolynomial

$$
\Delta(\lambda)=\lambda^2+(A+d_i)\lambda+d_iA+DB e^{-\lambda\tau_1}+DC e^{-\lambda(\tau_1+\tau_2)},\qquad \lambda\in\mathbb C.
$$

Set $H_1=D(B+C)-d_iA$. If $H_1\le 0$, then $\Delta$ has no zero on the imaginary axis.

**Proof.** At zero, $\Delta(0)=d_iA+DB+DC>0$. Since the coefficients and delays are real, $\Delta(-i\omega)=\overline{\Delta(i\omega)}$ for real $\omega$, so it suffices to rule out a root $i\omega$ with $\omega>0$. Equating real and imaginary parts at such a root gives:

$$
\begin{aligned}
\omega^2-d_iA &= DB\cos(\omega\tau_1)+DC\cos(\omega(\tau_1+\tau_2)),\\
(A+d_i)\omega &= DB\sin(\omega\tau_1)+DC\sin(\omega(\tau_1+\tau_2)).
\end{aligned}
$$

Squaring and adding gives:

$$
\omega^4+(A^2+d_i^2)\omega^2+d_i^2A^2
=D^2\bigl(B^2+C^2+2BC\cos(\omega\tau_2)\bigr).
$$

The left side is strictly greater than $d_i^2A^2$ because $\omega>0$. The right side is at most $D^2(B+C)^2$, which is at most $d_i^2A^2$ under $H_1\le 0$. Thus equality of the two sides is impossible even when $H_1=0$.

**Model connection.** In Li and Kuang’s two-delay glucose–insulin model, $A,B,C,D$ are computed from the derivatives at the steady state. With those coefficients, $\Delta(\lambda)=0$ is the characteristic equation.

## Sources

- J. Li and Y. Kuang, “Analysis of a Model of the Glucose‐Insulin Regulatory System with Two Delays,” *SIAM Journal on Applied Mathematics* 67(3) (2007), 757–776, <https://doi.org/10.1137/050634001>; [author-hosted published version](https://math.la.asu.edu/~kuang/paper/twodelay.pdf). Section 4, (4.2)–(4.3), the remark on $\Delta(0)$, and (4.8); Section 5, (5.1)–(5.2), p. 763; Section 5.1, estimate immediately preceding Proposition 5.1, p. 764.
