# Amplitude of the heart-period oscillation in the linearized vagal model

In the [minimal model of heart period and vagal tone](minimal-model-of-heart-period-and-vagal-tone.md)
with the linearized baroreflex and without respiratory gating, replace the respiratory inputs by a sinusoidal modulation
of the vagal signal. With $x = T_L$ and $y = C_{VN}$ this gives the linear system

$$\frac{dx}{dt} = -S_1 (x - x_0) + b_1 y, \qquad \frac{dy}{dt} = -S_2 (y - y_0) - b_2 x - d \sin(\omega t),$$

where $x_0 = T_{L0} - S_M/S_1$, $b_1 = c_0$, $y_0 = C_{VN0} + c_2 k_2/S_2 - c_3 \gamma\delta/(4 S_2)$ and
$b_2 = -c_3\gamma\delta^2/(4 V_c R_s)$, with $S_1 \ne 0$, $S_2 \ne 0$ and $V_c, R_s, \delta > 0$ so that these are defined
(page restriction, needed for the displayed formulas to be defined; not a statement of the source), and $d$ real. Suppose $S_1 + S_2 > 0$ and $S_1 S_2 + b_1 b_2 > 0$, and let $\omega > 0$. Then the
system has a unique periodic solution, every solution converges to it, and along it
$x(t) = \zeta + \Omega \sin(\omega t + \varphi)$ for constants $\zeta$ and $\varphi$, with amplitude

$$\Omega = \frac{|d\, b_1|}{\sqrt{\bigl(S_1^2 + S_2^2 - 2 b_1 b_2\bigr)\,\omega^2 + \bigl(S_1 S_2 + b_1 b_2\bigr)^2 + \omega^4}} .$$

The amplitude $\Omega$ stands for the size of the respiratory sinus arrhythmia in the model.

## Depends on

- [Minimal model of heart period and vagal tone](minimal-model-of-heart-period-and-vagal-tone.md), for
  the model being simplified

## Proof depends on

- [Hurwitz criterion for $2 \times 2$ real matrices](<../../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/hurwitz-criterion-for-two-by-two-matrices.md>): the coefficient matrix of the system is
  $\begin{pmatrix} -S_1 & b_1 \\ -b_2 & -S_2 \end{pmatrix}$, with trace $-(S_1 + S_2) < 0$ and determinant
  $S_1 S_2 + b_1 b_2 > 0$, so it is Hurwitz

- [Duhamel's formula (variation of constants)](<../../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md>): every solution of the forced linear system
  is given by the variation-of-constants formula, so two solutions differ by $e^{tA}$ applied to their initial difference
- [Exponential stability of linear differential equations](<../../../../../Analysis/ordinary-differential-equations/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md>): for a Hurwitz matrix $A$,
  $e^{tA} v \to 0$ exponentially, so every solution converges to any one periodic solution, which is therefore unique

## Expansion

The remaining step is a finite computation, not yet stated on a page: since $A$ is Hurwitz, $i\omega$ and $0$ are not
eigenvalues, so $\mathbf z_p(t) = -A^{-1}\mathbf c + \operatorname{Im}\bigl[(i\omega I - A)^{-1}\mathbf f_1\, e^{i\omega t}\bigr]$, with
$\mathbf c = (S_1 x_0, S_2 y_0)$ and $\mathbf f_1 = (0, -d)$, solves the system and is periodic. Its first component has
amplitude $|d\, b_1| / |\det(i\omega I - A)|$, and $\det(i\omega I - A) = (i\omega)^2 + (S_1 + S_2)\, i\omega + S_1 S_2 + b_1 b_2$,
whose modulus is the displayed square root.

## Sources

- A. Ben-Tal, S. S. Shamailov and J. F. Paton, "Central regulation of heart rate and the appearance of respiratory sinus arrhythmia: New insights from mathematical modeling", *Mathematical Biosciences* 255 (2014), 71–82, <https://doi.org/10.1016/j.mbs.2014.06.015>; PubMed Central author manuscript full text (PubMed Central JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4146737/>, Section 4.1.4, Equations (6)–(9) (the simplified linear system, the definitions of $x_0$, $y_0$, $b_1$ and $b_2$, the long-term solution $x(t) = \zeta + \Omega\sin(\omega t + \varphi)$ and the formula for $\Omega$). The source writes $\Omega = d b_1/\sqrt{\cdots}$ under its sign conventions ($\gamma < 0$, $b_2 > 0$) and states the formula for the long-term solution; the absolute value and the stability hypotheses $S_1 + S_2 > 0$, $S_1 S_2 + b_1 b_2 > 0$, which make the long-term solution unique and attracting, are stated here explicitly. The denominator is the modulus of $(i\omega)^2 + (S_1 + S_2)\, i\omega + S_1 S_2 + b_1 b_2$.
