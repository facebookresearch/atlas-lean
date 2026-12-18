# Tyson–Novák cell-cycle bistable hysteresis and checkpoints

This node covers the bistable switches of the eukaryotic cell cycle in the models of B. Novák and J. J. Tyson. Their 1993 paper analyses numerically a comprehensive model of M-phase control in *Xenopus* oocyte extracts and intact embryos, in which MPF (cyclin B–Cdc2) is switched on and off through its phosphorylation by Wee1 and dephosphorylation by Cdc25; it does not treat the Cdk–Cdh1 antagonism below. Tyson and Novák (2001) model the core antagonism between active cyclin B–Cdk ($X$) and its ubiquitin-ligase inhibitor APC–Cdh1 ($Y$), coupled to slow cell mass growth $m$, by Michaelis–Menten / Goldbeter–Koshland ODEs on the positive orthant. Using standard analytical and numerical methods, they show that, for their parameter values, mutual inhibition between Cdk and Cdh1 creates a Z-shaped (saddle-node–saddle-node) curve of steady states in the bifurcation parameter $m$:

1. For intermediate cell masses $m \in (m_{\text{low}}, m_{\text{high}})$, the system is bistable, with a stable low-Cdk (G1) steady state and a stable high-Cdk (S/G2/M) steady state separated by an unstable saddle.
2. Crossing the upper saddle-node $m_{\text{high}}$ triggers an irreversible jump to the high-Cdk state (Start, the G1–S transition), which small drops in $m$ cannot reverse because the lower saddle-node satisfies $m_{\text{low}} < m_{\text{high}}$ (hysteresis), so the cell cycle proceeds in one direction.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the two-variable Tyson–Novák Cdk–Cdh1 double-negative feedback ODE system parameterized by cell mass $m > 0$.
2. Nullcline intersection analysis showing two saddle-node bifurcations $0 < m_{\text{low}} < m_{\text{high}}$ for the source's parameter values (or under stated conditions on the Goldbeter–Koshland ultrasensitivity).
3. Bistability on $(m_{\text{low}}, m_{\text{high}})$ and hysteretic switching as $m$ crosses $m_{\text{high}}$, plus the coupling to the negative-feedback Cdc20 exit loop that produces relaxation cell-cycle oscillations, separating what is proved from what is computed numerically.

## Sources

- J. J. Tyson and B. Novák, "Regulation of the eukaryotic cell cycle: molecular antagonism, hysteresis, and irreversible transitions", *Journal of Theoretical Biology* 210 (2001), 249–263.
- B. Novák and J. J. Tyson, "Numerical analysis of a comprehensive model of M-phase control in *Xenopus* oocyte extracts and intact embryos", *Journal of Cell Science* 106 (1993), 1153–1168.
