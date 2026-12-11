# Mean-square end-to-end distance

**Mean-square end-to-end distance** (Kratky and Porod 1949). Let $(\Omega, P)$ be a
probability space and $u : \Omega \to \mathbb{R} \to \mathbb{R}^3$ a random tangent field that is
jointly measurable, has unit length $\|u\,\omega\,s\| = 1$ everywhere, and has correlation
$\mathbb{E}\,\langle u(s), u(s') \rangle = e^{-|s - s'|/\ell_p}$ for all $s, s' \in [0, L]$,
with $\ell_p > 0$ and $L \ge 0$. Then the end-to-end vector $R = \int_0^L u(s)\,ds$ satisfies
$\mathbb{E}\,\|R\|^2 = 2 \ell_p L - 2 \ell_p^2 (1 - e^{-L/\ell_p})$.

## Sources

- Kratky and Porod (1949); Tokmakoff, Section 9.2.
