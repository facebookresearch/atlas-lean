# Leading-logarithmic scale dependence of parton distributions

In leading-logarithmic QCD the Mellin moments of parton distributions at a scale $Q^2$ are a fixed matrix, depending only on the moment index and on $\alpha_s(Q^2)/\alpha_s(Q_0^2)$, applied to the moments at a reference scale $Q_0^2$. Feynman, Field and Fox used this to make the hard-scattering inputs scale dependent.

**Definition (to be completed).** Let $i$ range over a finite set of parton types (quark and antiquark flavors and the gluon). Scale-dependent distributions $G_i(x, Q^2)$, $0 < x \le 1$, $Q > \Lambda$, have Mellin moments

$$
M_i(n, Q^2) = \int_0^1 x^{n}\, G_i(x, Q^2)\, dx .
$$

They evolve at leading logarithmic order if, for every $n$ in a right half-plane where the integrals converge,

$$
M_i(n, Q^2) = \sum_j M_j(n, Q_0^2)\, R_{ji}(n, Q^2, Q_0^2), \qquad R(n, Q^2, Q_0^2) = \left( \frac{\alpha_s(Q_0^2)}{\alpha_s(Q^2)} \right)^{\Gamma(n)^{\mathsf T}/(2\pi b_0)},
$$

with $\alpha_s$ and $b_0$ from the leading-order coupling page and $\Gamma(n)$ the matrix of leading-order anomalous dimensions, the Mellin moments of the Altarelli–Parisi splitting functions (with the moment index shifted to match the $x^{n}$ convention above). The same form with a transposed matrix governs fragmentation functions $D_i^h(z, Q^2)$.

**Results a complete page states.** (i) For each $n$, $R$ is well defined and $R(n, Q^2, Q_0^2) \to 1$ as $Q \to Q_0$; (ii) the momentum moment is conserved: $\sum_i M_i(1, Q^2) = \sum_i M_i(1, Q_0^2)$, because the column sums of $\Gamma(1)$ vanish; (iii) quark-number moments (valence combinations at the moment index of $\int G\,dx$) are scale independent. These are consequences of the splitting functions' sum rules, not of data.

Scope: this is perturbative QCD, after Gross–Wilczek–Politzer and Altarelli–Parisi; Feynman, Field and Fox apply it and fit the reference distributions, they do not derive it. The page claims nothing about the existence of QCD or the validity of factorization beyond leading order.

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Proof depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: the four leading-order splitting functions $P_{qq}, P_{qg}, P_{gq}, P_{gg}$ as distributions on $(0, 1]$ with the plus prescription and $\delta(1 - x)$ terms, for $SU(3)$ color and $n_f$ flavors; their Mellin moments as explicit functions of $n$ (harmonic sums); the momentum and flavor sum rules for those moments, which give results (ii) and (iii); the solution of the linear evolution equation $dM_i/d\ln Q^2 = (\alpha_s(Q^2)/2\pi)\sum_j \Gamma_{ij}(n)\,M_j$ in the form above (diagonalizing the $2 \times 2$ singlet block); and the Mellin inversion theorem under which the moments determine $G(\cdot, Q^2)$. Acceptance: each statement fixes the moment-index convention, the normalization of $\Gamma$ against $b_0$, and the class of $n$ for which the moments exist.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Sec. III: moments Eqs. (3.4)–(3.5), pp. 3324–3325; fragmentation-function moments Eq. (3.8), p. 3326. https://doi.org/10.1103/PhysRevD.18.3320
- G. Altarelli and G. Parisi, "Asymptotic freedom in parton language", Nuclear Physics B 126 (1977), 298–318. https://doi.org/10.1016/0550-3213(77)90384-4
