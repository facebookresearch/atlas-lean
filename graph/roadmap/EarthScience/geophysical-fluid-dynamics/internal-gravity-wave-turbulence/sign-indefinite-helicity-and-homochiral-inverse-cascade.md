# Sign-indefinite helicity and the homochiral inverse energy cascade

Restricting three-dimensional Euler interactions to a single helical sign makes helicity sign-definite ($|\mathcal{H}(k)| = 2|k|E(k)$) and enforces a Fjørtoft-type flux inequality favoring inverse energy transfer, whereas sign-indefinite heterochiral triads allow purely downscale energy transfer.

**Theorem (Waleffe).** Let $k + p + q = 0$ be a wavevector triad ordered by $0 < |k| < |p| < |q|$, and let $(s_k, s_p, s_q) \in \{\pm 1\}^3$ be the helical signs of the interacting modes in the Waleffe decomposition (with per-mode densities $E(k) = \frac{1}{2}(|u_+(k)|^2 + |u_-(k)|^2)$ and $\mathcal{H}(k) = |k|(|u_+(k)|^2 - |u_-(k)|^2)$).

1. **Homochiral sign-definite constraint and triad instability:** When the flow is projected onto a single chirality sector (all modes have $s = +1$, so only homochiral Class I triads $(+, +, +)$ interact), the spectral helicity density obeys $\mathcal{H}(k) = 2|k| E(k) \ge 0$ identically. In any steady forced-dissipative balance with energy injection $P_f > 0$ at shell $k_f$ (helicity injection $H_f = 2 k_f P_f$), infrared dissipation in $k \le k_- < k_f$ ($P_- \ge 0$, $0 \le H_- \le 2 k_- P_-$), and ultraviolet dissipation in $k \ge k_+ > k_f$ ($P_+ \ge 0$, $H_+ \ge 2 k_+ P_+$), conservation forces

    $$
    \frac{P_+}{P_f} \le \frac{k_f}{k_+}, \qquad \frac{H_-}{H_f} \le \frac{k_-}{k_f},
    $$

    so $P_- / P_f \to 1$ and $H_+ / H_f \to 1$ in the wide-range limit $k_- / k_f \to 0$, $k_f / k_+ \to 0$. Moreover, in an isolated homochiral three-mode Euler triad with **nonzero triadic interaction coefficient** (equivalently non-collinear wavevectors whose helical basis triple product $h_+(p) \times h_+(q) \cdot h_+(k)$ does not vanish; Alexakis and Biferale 2018, Eq. (103)), the single-mode steady state concentrated in the intermediate wavenumber $p$ is the unique linearly unstable single-mode steady state (while the single-mode steady states in $k$ and $q$ are linearly neutrally stable), and small perturbations to the $p$-mode steady state grow simultaneously in both $k < p$ and $q > p$.

2. **Heterochiral direct-cascade channel:** In a heterochiral triad with $s_k = s_p = -s_q$ (Class IV) or $s_p = -s_k = -s_q$ (Class III), the sign-indefinite helicity conservation relation $s_k|k|\Delta E_k + s_p|p|\Delta E_p + s_q|q|\Delta E_q = 0$ admits direct transfer of energy out of the smallest wavenumber $k$ simultaneously into both larger wavenumbers $p$ and $q$.

## Depends on

- [Waleffe helical mode decomposition and triadic conservation](helical-mode-decomposition-and-triad-classes.md)
- [Fjørtoft dual-cascade direction for four-wave turbulence](../../../Physics/waves-and-acoustics/weak-wave-turbulence/fjortoft-dual-cascade-direction-for-four-wave-turbulence.md)

## Proof depends on

- [Waleffe helical mode decomposition and triadic conservation](helical-mode-decomposition-and-triad-classes.md)
- [Fjørtoft dual-cascade direction for four-wave turbulence](../../../Physics/waves-and-acoustics/weak-wave-turbulence/fjortoft-dual-cascade-direction-for-four-wave-turbulence.md)

## Sources

- F. Waleffe, *The nature of triad interactions in homogeneous turbulence*, Phys. Fluids A 4(2) (1992), 350–363, Section IV, [DOI:10.1063/1.858309](https://doi.org/10.1063/1.858309).
- L. Biferale, S. Musacchio, and F. Toschi, *Inverse energy cascade in three-dimensional isotropic turbulence*, Phys. Rev. Lett. 108 (2012), 164501, [DOI:10.1103/physrevlett.108.164501](https://doi.org/10.1103/physrevlett.108.164501).
- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Section 4.1 (Eq. (103)) and Section 4.1.2, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001) (author copy: [arXiv:1808.06186](https://arxiv.org/abs/1808.06186)).
