# Leading-logarithmic scale dependence of parton distributions

Feynman, Field and Fox make the hard-scattering inputs scale dependent through Mellin moments: the moments of the parton distributions at a scale $Q^2$ are a known matrix applied to the moments at a reference scale $Q_0^2$. The matrix comes from perturbative QCD by other authors and is not derived in their paper.

**Definition.** Let $i$ range over the nine constituent types $u, d, s, c, \bar u, \bar d, \bar s, \bar c$ and the gluon. Scale-dependent distributions $G_i(x, Q^2)$, $0 < x \le 1$, have the Mellin moments

$$
M_i(n, Q^2) = \int_0^1 x^{n}\, G_i(x, Q^2)\, dx ,
$$

and they evolve at leading logarithmic order if

$$
M_j(n, Q^2) = \sum_{i} M_i(n, Q_0^2)\, R_{ij}(n, Q^2, Q_0^2)
$$

for the evolution matrix $R$ of leading-order QCD with scale parameter $\Lambda$, whose entries the expansion pages define; fragmentation functions $D_i^h(z, Q^2)$ evolve by the analogous formula with a different matrix.

**What the source states and what is added.** Feynman, Field and Fox state Eq. (3.4), the $x^n$ moments, and Eq. (3.5), with $R_{ij}(n, Q^2, Q_0^2)$ "a known matrix (depending on $\Lambda$)" and $i$ running over the nine types listed above; the distributions at $Q^2$ are recovered "by inverting (3.4) by an inverse Mellin transform", following their Ref. 18 (pp. 3324–3325). For fragmentation functions they write the same form, Eq. (3.8), with a matrix "simply related (but not equal to)" $R$ (p. 3326). They do not give $R$ explicitly, do not state sum rules for it, and fit the reference distributions to data; the coupling they use is Eq. (3.1), on the [leading-order coupling page](leading-order-strong-coupling.md). Everything about $R$ beyond Eq. (3.5) belongs to the QCD literature, not to this paper, and is stated on the expansion pages.

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Proof depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)

## Expansion

This node is to be broken down. A good expansion adds pages, each sourced from the QCD papers that state them (Altarelli and Parisi; the analysis the 1978 paper cites as its Ref. 18), for: the four leading-order splitting functions $P_{qq}, P_{qg}, P_{gq}, P_{gg}$ as distributions on $(0, 1]$ with their plus prescriptions and $\delta(1 - x)$ terms, for $SU(3)$ color and $n_f$ flavors; their Mellin moments as explicit functions of $n$ in the $x^n$ convention of Eq. (3.4); the linear evolution equation for the moments and its solution, which defines $R$ as a function of $\alpha_s(Q_0^2)/\alpha_s(Q^2)$; the momentum and quark-number sum rules for the moments and their consequences for $R$; and the Mellin inversion theorem under which the moments determine $G(\cdot, Q^2)$. Acceptance: each statement fixes the moment-index convention, the normalization of the splitting functions against the coupling, and the set of $n$ for which the moments exist, and cites the edition it was checked against.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Sec. III: Eqs. (3.4)–(3.5), pp. 3324–3325; Eq. (3.8), p. 3326. https://doi.org/10.1103/PhysRevD.18.3320. Open copy of the published article in the authors' institutional repository: https://authors.library.caltech.edu/records/a8xmb-q6107
- G. Altarelli and G. Parisi, "Asymptotic freedom in parton language", Nuclear Physics B 126 (1977), 298–318. https://doi.org/10.1016/0550-3213(77)90384-4
