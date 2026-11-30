# Magnetic energy of two coupled circuits bounds their mutual inductance

The energy $\tfrac12 L_1 I_1^2 + \tfrac12 L_2 I_2^2 + M I_1 I_2$ of two coupled circuits is positive for all nonzero currents exactly when $L_1 > 0$ and $M^2 < L_1 L_2$, so the coupling coefficient $M/\sqrt{L_1 L_2}$ lies strictly between $-1$ and $1$.

Let $L_1, L_2, M \in \mathbb R$ and

$$U(I_1, I_2) = \tfrac12 L_1 I_1^2 + \tfrac12 L_2 I_2^2 + M I_1 I_2 .$$

Then $U(I_1, I_2) > 0$ for all $(I_1, I_2) \ne (0, 0)$ if and only if $L_1 > 0$ and $L_1 L_2 > M^2$ (then also $L_2 > 0$). For $L_1 \ne 0$,

$$U = \tfrac12 L_1 \Big(I_1 + \frac{M}{L_1} I_2\Big)^2 + \tfrac12 \Big(L_2 - \frac{M^2}{L_1}\Big) I_2^2 .$$

In that case $|M| < \sqrt{L_1 L_2}$ and $M = k\sqrt{L_1 L_2}$ with $-1 < k < 1$. Similarly $U \ge 0$ for all currents if and only if $L_1 \ge 0$, $L_2 \ge 0$ and $L_1 L_2 \ge M^2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

$U$ is the quadratic form of the symmetric matrix $\tfrac12\begin{pmatrix} L_1 & M \\ M & L_2\end{pmatrix}$; apply Sylvester's criterion, or complete the square as displayed. The physical input is that the energy stored in the magnetic field, $\tfrac{\epsilon_0 c^2}{2}\int |B|^2$, cannot be negative, and is positive unless both currents vanish; the source derives $U$ from the work done against the induced electromotive forces.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 17-6, Eq. (17.30), and Section 17-8, Eqs. (17.37)–(17.43) and (17.48); free online edition, California Institute of Technology, [Chapter 17](https://www.feynmanlectures.caltech.edu/II_17.html).
