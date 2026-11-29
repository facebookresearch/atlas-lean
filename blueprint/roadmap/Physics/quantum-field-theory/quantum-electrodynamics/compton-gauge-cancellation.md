# Gauge cancellation in the lowest-order Compton amplitude

In the second-order Compton matrix, replacing one photon polarization by that photon's momentum gives an amplitude whose matrix element between Dirac spinors vanishes: the two orderings of emission and absorption cancel exactly. This is the tree-level case of the gauge (Ward) identity.

**Setting.** Let $\gamma^0, \dots, \gamma^3$ be $4 \times 4$ complex matrices with $\gamma^\mu\gamma^\nu + \gamma^\nu\gamma^\mu = 2\eta^{\mu\nu}1$, $\eta = \mathrm{diag}(1,-1,-1,-1)$, and write $\not a = \eta_{\mu\nu} a^\mu \gamma^\nu$ for $a \in \mathbb{C}^4$. Fix $m > 0$ and real four-vectors $p_1, p_2, q_1, q_2$ with $p_1 + q_1 + q_2 = p_2$ (both photon momenta counted as absorbed; an emitted photon of momentum $k$ has $q = -k$). Let $u_1, u_2 \in \mathbb{C}^4$ satisfy $\not p_1 u_1 = m u_1$ and $\bar u_2 \not p_2 = m \bar u_2$, where $\bar u = u^\dagger \gamma^0$. Assume

$$
(p_1 + q_1)^2 \ne m^2, \qquad (p_1 + q_2)^2 \ne m^2,
$$

so that the matrices $\not p_1 + \not q_1 - m$ and $\not p_1 + \not q_2 - m$ are invertible. For polarization vectors $e_1, e_2 \in \mathbb{C}^4$ define Feynman's Compton matrix

$$
M(e_1, e_2) = \not e_2\,(\not p_1 + \not q_1 - m)^{-1}\,\not e_1 + \not e_1\,(\not p_1 + \not q_2 - m)^{-1}\,\not e_2 .
$$

**Theorem.** For every $e_1$,

$$
\bar u_2\, M(e_1, q_2)\, u_1 = 0, \qquad \bar u_2\, M(q_1, e_1)\, u_1 = 0 .
$$

No mass-shell condition on $q_1, q_2$ is needed, and the result holds for each pair of spinors separately, before any spin sum.

## Depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Proof depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Expansion

The proof uses only the identity, Feynman's Eq. (34),

$$
(\not p + \not q - m)^{-1}\, \not q\, (\not p - m)^{-1} = (\not p - m)^{-1} - (\not p + \not q - m)^{-1},
$$

which is $\not q = (\not p + \not q - m) - (\not p - m)$ multiplied by the two inverses. With $e_2 = q_2$, the second term acts on $u_1$ through $(\not p_1 + \not q_2 - m)^{-1}\not q_2 u_1 = u_1$, and the first term, using $\not q_2 = (\not p_2 - m) - (\not p_1 + \not q_1 - m)$ and $\bar u_2(\not p_2 - m) = 0$, gives $-\bar u_2 \not e_1 u_1$. The two cancel. The matrix inverse formula $(\not p - m)^{-1} = (\not p + m)(p^2 - m^2)^{-1}$ on the dependency page supplies the invertibility hypotheses. Feynman states the cancellation for all orders of external potentials and suggests the Compton case as the example; the general $N$-potential telescoping argument is a natural follow-up page. The identity is about the free amplitude at fixed order only; it says nothing about a construction of interacting QED. Ward's identity for the full vertex is a separate, later result.

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789: Compton matrix Eq. (15), p. 776; gauge-invariance argument with the Compton example, p. 780, and Eq. (34), p. 781. https://doi.org/10.1103/PhysRev.76.769
- J. C. Ward, "An Identity in Quantum Electrodynamics", Physical Review 78 (1950), 182. https://doi.org/10.1103/PhysRev.78.182
