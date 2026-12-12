# Homothety classes of period pairs and the modular group

For period pairs, with
$\Delta = g_2^3 - 27 g_3^2$:

1. if the lattices of $L$ and $L'$ satisfy $\Lambda' = c\Lambda$ with $c \ne 0$, then
   $g_2(L') = c^{-4} g_2(L)$, $g_3(L') = c^{-6} g_3(L)$, $\Delta(L') = c^{-12}\Delta(L)$ and
   $j(L') = j(L)$ for the $j$-invariant `PeriodPair.jInvariant`, $j = 1728\, g_2^3 / \Delta$
   (with $x / 0 = 0$, so no hypothesis $\Delta(L) \ne 0$ is needed);
2. every period pair is homothetic to $(1, \tau)$ for some $\tau$ in the upper half-plane;
3. for $\tau, \tau' \in \mathbb{H}$, the period pairs $(1, \tau)$ and $(1, \tau')$ are homothetic
   if and only if $\tau' = \gamma\tau$ for some $\gamma \in \mathrm{SL}_2(\mathbb{Z})$
   (`PeriodPair.isHomothetic_ofTau_iff`).

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021, Chapter III, §1, Proposition 1.1 and the bijection (20), pp. 85–86; §2, p. 89; §3, proof of Theorem 3.10, p. 96.
