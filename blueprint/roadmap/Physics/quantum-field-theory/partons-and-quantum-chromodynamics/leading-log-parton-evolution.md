# Leading-logarithmic scale dependence of parton distributions

Feynman, Field and Fox make the hard-scattering inputs scale dependent through Mellin moments: the moments of the parton distributions at a scale $Q^2$ are a known matrix applied to the moments at a reference scale $Q_0^2$. They take the matrix from the QCD analysis of their Ref. 18; Sections III B–C use it without displaying its entries.

**Definition.** Let $i$ range over the nine constituent types $u, d, s, c, \bar u, \bar d, \bar s, \bar c$ and the gluon. For $Q^2,Q_0^2>0$ and moment indices $n$ for which the integrals converge, the scale-dependent distributions $G_i(x, Q^2)$, $0 < x \le 1$, have Mellin moments

$$
M_i(n, Q^2) = \int_0^1 x^{n}\, G_i(x, Q^2)\, dx ,
$$

and they evolve at leading logarithmic order if

$$
M_j(n, Q^2) = \sum_{i} M_i(n, Q_0^2)\, R_{ij}(n, Q^2, Q_0^2)
$$

for the evolution matrix $R$ of leading-order QCD with scale parameter $\Lambda$. This page does not fix the entries of $R$: they are to be defined on expansion pages not yet written (see Expansion), and until then $R$ is a parameter of the definition. Fragmentation functions $D_i^h(z, Q^2)$ evolve by the analogous formula with a different matrix.

**Source conventions.** Sections III B–C of Feynman, Field and Fox specify the moment convention and the order of the matrix indices. In Eqs. (3.4)–(3.5) the moments form a row vector: $M(Q^2)=M(Q_0^2)R$. The authors obtain the distributions by inverse Mellin transformation and choose the reference distributions at $Q_0^2=4\,\mathrm{GeV}^2$ to match data. For example, their input gluon distribution is $xG(x,Q_0^2)=(1+9x)(1-x)^4$ (p. 3325); this is a model input, not a QCD prediction. Eqs. (3.7)–(3.8) apply the same $z^n$ convention to the fragmentation moments and evolve them with a related but distinct matrix $\bar R$. The [leading-order coupling](leading-order-strong-coupling.md) is their Eq. (3.1).

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Proof depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)

## Expansion

This node is to be broken down. A good expansion adds pages, each sourced from the QCD papers that state them (Altarelli and Parisi; the analysis the 1978 paper cites as its Ref. 18), for: the four leading-order splitting functions $P_{qq}, P_{qg}, P_{gq}, P_{gg}$ as distributions on $(0, 1]$ with their plus prescriptions and $\delta(1 - x)$ terms, for $SU(3)$ color and $n_f$ flavors; their Mellin moments as explicit functions of $n$ in the $x^n$ convention of Eq. (3.4); the linear evolution equation for the moments and its solution, which defines $R$ as a function of $\alpha_s(Q_0^2)/\alpha_s(Q^2)$; the momentum and quark-number sum rules for the moments and their consequences for $R$; and the Mellin inversion theorem under which the moments determine $G(\cdot, Q^2)$. Acceptance: each statement fixes the moment-index convention, the normalization of the splitting functions against the coupling, and the set of $n$ for which the moments exist, and cites the edition it was checked against.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343: Sec. III B, Eqs. (3.4)–(3.5), the nine constituent types, the inverse Mellin transform and the reference distributions, pp. 3324–3325; Sec. III C, Eqs. (3.7)–(3.8), p. 3326. https://doi.org/10.1103/PhysRevD.18.3320. Open copy of the published article (a scan of the journal pages) in the authors' institutional repository: https://authors.library.caltech.edu/records/a8xmb-q6107 (file: https://authors.library.caltech.edu/api/records/a8xmb-q6107/files/FEYprd78.pdf/content; pp. 3324–3326 are pages 5–7 of the file)
- G. Altarelli and G. Parisi, "Asymptotic freedom in parton language", Nuclear Physics B 126 (1977), 298–318. https://doi.org/10.1016/0550-3213(77)90384-4
