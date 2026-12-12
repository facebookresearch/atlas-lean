# Argument principle for a positively oriented parallelogram

Let
$\Omega \subseteq \mathbb{C}$ be open, $f : \mathbb{C} \to \mathbb{C}$ meromorphic at every
point of $\Omega$, and $z_0, \omega_1, \omega_2 \in \mathbb{C}$ with
$\operatorname{Im}(\omega_2 / \omega_1) > 0$. Let
$D = \{z_0 + t_1\omega_1 + t_2\omega_2 : 0 < t_1, t_2 < 1\}$ be the open parallelogram and
$\overline{D} = \{z_0 + t_1\omega_1 + t_2\omega_2 : 0 \le t_1, t_2 \le 1\}$ the closed one.
Suppose that $\overline{D} \subseteq \Omega$ and that the meromorphic order
$\operatorname{ord}_P f$ is $0$ at every $P \in \overline{D} \setminus D$. Then only finitely many
$P \in D$ have $\operatorname{ord}_P f \ne 0$, and

$$\oint_{\partial D} \frac{f'(z)}{f(z)}\,dz = 2\pi i \sum_{P \in D} \operatorname{ord}_P f,$$

where the left side is `parallelogramBoundaryIntegral (logDeriv f) z₀ ω₁ ω₂`, the integral along
$z_0 \to z_0 + \omega_1 \to z_0 + \omega_1 + \omega_2 \to z_0 + \omega_2 \to z_0$, and
$\operatorname{ord}_P f$ is `(meromorphicOrderAt f P).untop₀`.

The order of $f$ is finite at every point of $\overline{D}$: this follows from the hypotheses, as
$\overline{D}$ is connected and meets the boundary, where the order is $0$. The finiteness of the
zeros and poles in $D$ is part of the conclusion. The proof applies the argument principle for a
closed curve (`MeromorphicOn.argument_principle`) to `parallelogramPath z₀ ω₁ ω₂`, which is
injective on $[0, 1)$, has inside $D$ (`inside_range_parallelogramPath`) and winds once around
every point of $D$ (`windingNumber_parallelogramPath`).

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., Chapter III, §2, proof of Proposition 2.1, p. 87: the residue theorem applied to $f'/f$ over the boundary of the period parallelogram $D$, with $\operatorname{Res}_P(f'/f) = \operatorname{ord}_P(f)$.
