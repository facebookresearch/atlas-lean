# Upper-half-plane analyticity of a causal linear susceptibility

A real-valued causal linear response kernel $\chi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ vanishing for $t < 0$ has frequency-domain susceptibility $\hat\chi(\omega) = \int_0^\infty \chi(t)e^{i\omega t}\,dt$ holomorphic on $\operatorname{Im}\omega > 0$, continuous on $\operatorname{Im}\omega \ge 0$, and obeying $\hat\chi(-\bar\omega) = \overline{\hat\chi(\omega)}$.

**Theorem.** Let $\chi : \mathbb{R} \to \mathbb{R}$ be a real-valued causal linear susceptibility kernel satisfying $\chi(t) = 0$ for all $t < 0$ and $\chi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. Define its complex frequency-domain susceptibility on the closed upper half-plane $\overline{\mathbb{C}}_+ = \{\operatorname{Im}\omega \ge 0\}$ by

$$
\hat\chi(\omega) = \int_0^\infty \chi(t)\,e^{i\omega t}\,dt.
$$

Then:

**1. Holomorphy and boundary regularity.** $\hat\chi$ is holomorphic on the open upper half-plane $\mathbb{C}_+ = \{\operatorname{Im}\omega > 0\}$, bounded and uniformly continuous on $\overline{\mathbb{C}}_+$ with $|\hat\chi(\omega)| \le \|\chi\|_1$, and lies in the Hardy space $H^2(\mathbb{C}_+)$ with boundary $L^2$ norm squared $2\pi\|\chi\|_2^2 < \infty$.

**2. Decay at infinity.** By the Riemann–Lebesgue lemma and dominated convergence, $\hat\chi(\omega) \to 0$ as $|\omega| \to \infty$ uniformly in $\overline{\mathbb{C}}_+$.

**3. Reality (crossing) symmetry.** Because $\chi$ is real-valued,

$$
\hat\chi(-\bar\omega) = \overline{\hat\chi(\omega)} \qquad (\omega \in \overline{\mathbb{C}}_+).
$$

In particular, for real $\omega$, $\operatorname{Re}\hat\chi(\omega)$ is even and $\operatorname{Im}\hat\chi(\omega)$ is odd.

## Context

Analytical foundation connecting physical causality (no polarization before an applied field) to complex function theory, preparing the Kramers–Kronig dispersion relations.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $\operatorname{Im}\omega > 0$, $|e^{i\omega t}| = e^{-(\operatorname{Im}\omega)t}$ decays exponentially on $t \ge 0$, so differentiation under the integral sign (or Morera's theorem with Fubini) shows $\hat\chi$ is holomorphic on $\mathbb{C}_+$. Dominated convergence gives continuity up to $\operatorname{Im}\omega = 0$ and Plancherel gives the $H^2$ norm. Conjugating $\int_0^\infty \chi(t)e^{i\omega t}\,dt$ with real $\chi(t)$ gives $\int_0^\infty \chi(t)e^{-i\bar\omega t}\,dt = \hat\chi(-\bar\omega)$.

## Sources

- E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed. (Oxford University Press, 1948), Theorem 95, pp. 128–131.
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 7.10, Eqs. (7.108)–(7.115), pp. 330–333.
- H. M. Nussenzveig, *Causality and Dispersion Relations* (Academic Press, 1972), Chapter 1, [ScienceDirect](https://doi.org/10.1016/S0076-5392(08)63161-6).
