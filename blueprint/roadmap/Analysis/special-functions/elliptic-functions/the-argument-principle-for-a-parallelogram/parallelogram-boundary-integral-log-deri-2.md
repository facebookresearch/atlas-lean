# Argument principle for a parallelogram

Let $\Omega \subseteq \mathbb{C}$ be open,
$f : \mathbb{C} \to \mathbb{C}$ meromorphic at every point of $\Omega$, and
$z_0, \omega_1, \omega_2 \in \mathbb{C}$ with $\operatorname{Im}(\omega_2 / \omega_1) \ne 0$, that
is, $\omega_1, \omega_2$ linearly independent over $\mathbb{R}$. Let
$D = \{z_0 + t_1\omega_1 + t_2\omega_2 : 0 < t_1, t_2 < 1\}$ be the open parallelogram and
$\overline{D} = \{z_0 + t_1\omega_1 + t_2\omega_2 : 0 \le t_1, t_2 \le 1\}$ the closed one. Suppose
that $\overline{D} \subseteq \Omega$ and that the meromorphic order $\operatorname{ord}_P f$ is
$0$ at every $P \in \overline{D} \setminus D$. Then only finitely many $P \in D$ have
$\operatorname{ord}_P f \ne 0$, and

$$\oint_{\partial D} \frac{f'(z)}{f(z)}\,dz = 2\pi i\,\sigma \sum_{P \in D} \mathrm{ord}_P f,$$

where the left side is `parallelogramBoundaryIntegral (logDeriv f) z₀ ω₁ ω₂`, the integral along
$z_0 \to z_0 + \omega_1 \to z_0 + \omega_1 + \omega_2 \to z_0 + \omega_2 \to z_0$,
$\operatorname{ord}_P f$ is `(meromorphicOrderAt f P).untop₀`, and $\sigma = 1$ if
$\operatorname{Im}(\omega_2/\omega_1) > 0$ (the path runs counterclockwise) and $\sigma = -1$
otherwise.

Neither the finiteness of $\operatorname{ord}_P f$ on $\overline{D}$ nor the finiteness of the
set of zeros and poles in $D$ is assumed. The first follows from the hypotheses, because
$\overline{D}$ is connected and meets the boundary, where the order is $0$; the second is part of
the conclusion.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., Chapter III, §2, proof of Proposition 2.1, p. 87: the residue theorem applied to $f'/f$ over the boundary of the period parallelogram $D$, with $\operatorname{Res}_P(f'/f) = \operatorname{ord}_P(f)$.
