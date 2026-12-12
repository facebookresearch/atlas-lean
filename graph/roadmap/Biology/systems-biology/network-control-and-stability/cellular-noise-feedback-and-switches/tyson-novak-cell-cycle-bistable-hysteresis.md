# Tyson–Novák cell-cycle bistable hysteresis and checkpoint theorem

This node covers the dynamical-systems theory of eukaryotic cell-cycle checkpoints due to B. Novák and J. J. Tyson (1993, 2001). Model the core antagonism between active cyclin B–Cdk1 ($X$) and its ubiquitin-ligase inhibitor APC/C–Cdh1 ($Y$) coupled to slow cell mass growth $m$ by the coupled Michaelis–Menten / Goldbeter–Koshland ODEs on the positive orthant. Novák and Tyson proved that mutual inhibition between Cdk1 and Cdh1 creates a Z-shaped (saddle-node–saddle-node) bifurcation curve in the bifurcation parameter $m$:

1. For intermediate cell masses $m \in (m_{\text{low}}, m_{\text{high}})$, the system is bistable, possessing both a stable low-Cdk1 (G1) equilibrium and a stable high-Cdk1 (S/G2/M) equilibrium separated by an unstable saddle.
2. Crossing the upper saddle-node bifurcation $m_{\text{high}}$ triggers an irreversible jump to the high-Cdk1 state (Start/G1–S transition), which cannot reverse upon small drops in $m$ because the lower saddle-node threshold satisfies $m_{\text{low}} < m_{\text{high}}$ (hysteresis), ensuring unidirectional cell-cycle progression.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the canonical two-variable Novák–Tyson Cdk1–Cdh1 double-negative feedback ODE system parameterized by cell mass $m > 0$.
2. Nullcline intersection analysis proving existence of two saddle-node bifurcations $0 < m_{\text{low}} < m_{\text{high}}$ under sufficiently sharp Goldbeter–Koshland ultrasensitivity.
3. Proof of bistability on $(m_{\text{low}}, m_{\text{high}})$ and irreversible hysteretic switching as $m$ crosses $m_{\text{high}}$, plus coupling to the negative-feedback Cdc20 exit loop producing relaxation cell-cycle oscillations.

## Sources

- J. J. Tyson and B. Novák, "Regulation of the eukaryotic cell cycle: molecular antagonism, hysteresis, and irreversible transitions", *Journal of Theoretical Biology* 210 (2001), 249–263.
- B. Novák and J. J. Tyson, "Numerical analysis of a comprehensive model of M-phase control in *Xenopus* oocyte extracts and intact embryos", *Journal of Cell Science* 106 (1993), 1153–1168.
