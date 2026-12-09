# Gauge cancellation in the lowest-order Compton amplitude

In the second-order Compton matrix, replacing one photon polarization by that photon's momentum gives an amplitude whose matrix element between Dirac spinors vanishes: the two orderings of emission and absorption cancel exactly. This is the tree-level case of the gauge (Ward) identity.

**Setting.** Let `$\gamma^0, \dots, \gamma^3$` be `$4 \times 4$` complex matrices with `$\gamma^\mu\gamma^\nu + \gamma^\nu\gamma^\mu = 2\eta^{\mu\nu}1$`, `$\eta = \mathrm{diag}(1,-1,-1,-1)$`, and write `$\not a = \eta_{\mu\nu} a^\mu \gamma^\nu$` for `$a \in \mathbb{C}^4$`. Four-vector coordinates are indexed by `Fin 1 ⊕ Fin 3`, with time coordinate `Sum.inl 0`, and spinor coordinates by `Fin 4`; real four-vectors are viewed in `$\mathbb{C}^4$` for slash contractions. Fix `$m > 0$` and real four-vectors `$p_1, p_2, q_1, q_2$` with `$p_1 + q_1 + q_2 = p_2$` (both photon momenta counted as absorbed; an emitted photon of momentum `$k$` has `$q = -k$`). Let `$u_1, u_2 \in \mathbb{C}^4$` satisfy `$\not p_1 u_1 = m u_1$` and `$\bar u_2 \not p_2 = m \bar u_2$`, where `$\bar u = u^\dagger \gamma^0$`. Assume

$$
(p_1 + q_1)^2 \ne m^2, \qquad (p_1 + q_2)^2 \ne m^2,
$$

where `$a^2 = \eta_{\mu\nu}a^\mu a^\nu$`, so that the matrices `$\not p_1 + \not q_1 - mI$` and `$\not p_1 + \not q_2 - mI$` are invertible, with `$I$` the identity matrix. For polarization vectors `$e_1, e_2 \in \mathbb{C}^4$` define Feynman's Compton matrix

$$
M(e_1, e_2) = \not e_2\,(\not p_1 + \not q_1 - mI)^{-1}\,\not e_1 + \not e_1\,(\not p_1 + \not q_2 - mI)^{-1}\,\not e_2 .
$$

**Theorem.** For every `$e_1 \in \mathbb{C}^4$`,

$$
\bar u_2\, M(e_1, q_2)\, u_1 = 0, \qquad \bar u_2\, M(q_1, e_1)\, u_1 = 0 .
$$

No mass-shell condition on `$q_1, q_2$` is needed, and the result holds for each pair of spinors separately, before any spin sum.

## Expansion

The proof uses only the identity, Feynman's Eq. (34),

$$
(\not p + \not q - m)^{-1}\, \not q\, (\not p - m)^{-1} = (\not p - m)^{-1} - (\not p + \not q - m)^{-1},
$$

which is $\not q = (\not p + \not q - m) - (\not p - m)$ multiplied by the two inverses. With $e_2 = q_2$, the second term acts on $u_1$ through $(\not p_1 + \not q_2 - m)^{-1}\not q_2 u_1 = u_1$, and the first term, using $\not q_2 = (\not p_2 - m) - (\not p_1 + \not q_1 - m)$ and $\bar u_2(\not p_2 - m) = 0$, gives $-\bar u_2 \not e_1 u_1$. The two cancel. Only the invertibility of the two denominators, assumed in the setting, is used; no explicit inverse formula is needed. Feynman states the cancellation for all orders of external potentials and suggests the Compton case as the example; the general $N$-potential telescoping argument is a natural follow-up page. The identity is about the free amplitude at fixed order only; it says nothing about a construction of interacting QED. Ward's identity for the full vertex is a separate, later result.

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789: Compton matrix Eq. (15), Sec. 4, p. 776; Sec. 8, the gauge-invariance argument with the Compton example ("try putting $e_2 = q_2$ in the matrix (15) for the Compton Effect"), p. 780, and Eq. (34) with the telescoping sum, p. 781. https://doi.org/10.1103/PhysRev.76.769. Open copy of the published article (a scan of the journal pages) in the author's institutional repository: https://authors.library.caltech.edu/records/ppc9p-p4r89 (pp. 776 and 780–781 are pages 8 and 12–13 of the file)
- J. C. Ward, "An Identity in Quantum Electrodynamics", Physical Review 78 (1950), 182. https://doi.org/10.1103/PhysRev.78.182
