# Asymptotic completeness for short-range Schrödinger Hamiltonians

For short-range two-body and $N$-body Schrödinger Hamiltonians, Mourre's positive commutator method and propagation estimates prove asymptotic completeness: every scattering state decomposes into asymptotic cluster channels.

Let $H = -\Delta + V$ on $L^2(\mathbb{R}^d)$ ($d \ge 1$) be a two-body Schrödinger operator with real short-range potential $V$ satisfying $(1 + |x|)^{1+\varepsilon} V(-\Delta + 1)^{-1}$ compact for some $\varepsilon > 0$ (for example, $|V(x)| \le C(1 + |x|)^{-1-\varepsilon}$); or more generally let $H = -\Delta_X + \sum_{i < j} V_{ij}(x_i - x_j)$ be an $N$-body Schrödinger Hamiltonian with short-range pair potentials obeying

$$
|V_{ij}(y)| + (1 + |y|)|\nabla V_{ij}(y)| \le C(1 + |y|)^{-1 - \varepsilon}
$$

(the Agmon–Kato–Kuroda and Sigal–Soffer short-range class).

**Theorem (Two-body and $N$-body short-range asymptotic completeness).**

1. **Two-body case:** The Møller wave operators $W_\pm(H, -\Delta)$ exist and are asymptotically complete: $\operatorname{ran} W_\pm = \mathcal{H}_{\mathrm{ac}}(H)$, $\mathcal{H}_{\mathrm{ac}}(H) = \mathcal{H}_{\mathrm{pp}}(H)^\perp$, and $\sigma_{\mathrm{sc}}(H) = \emptyset$.
2. **$N$-body case (Sigal–Soffer 1987):** Letting $a$ range over all cluster decompositions with $\#(a) \ge 2$ and $P^a_{\mathrm{pp}}$ be the projection onto the bound states of the internal cluster Hamiltonian $H^a_{\mathrm{int}}$, the channel wave operators

$$
W^a_\pm = \operatorname{s-lim}_{t \to \pm\infty} e^{itH} e^{-itH^a} (P^a_{\mathrm{pp}} \otimes I_{X_a})
$$

exist, have mutually orthogonal ranges, and satisfy asymptotic completeness:

$$
\mathcal{H}_{\mathrm{pp}}(H)^\perp = \bigoplus_{\#(a) \ge 2} \operatorname{ran} W^a_+ = \bigoplus_{\#(a) \ge 2} \operatorname{ran} W^a_-, \qquad \sigma_{\mathrm{sc}}(H) = \emptyset.
$$

## Depends on

- [Asymptotic completeness and unitarity of the scattering operator](asymptotic-completeness-and-scattering-matrix.md)
- [Cook–Kuroda criterion for existence of wave operators](cook-kuroda-criterion.md)
- [Mourre's theorem and the limiting absorption principle](limiting-absorption-principle-from-mourre-estimate.md)
- [HVZ theorem for the essential spectrum of N-body Hamiltonians](../unbounded-spectral-theory-and-hamiltonians/hvz-theorem-n-body-essential-spectrum.md)

## Proof depends on

- [Mourre's theorem and the limiting absorption principle](limiting-absorption-principle-from-mourre-estimate.md)
- [Cook–Kuroda criterion for existence of wave operators](cook-kuroda-criterion.md)
- [HVZ theorem for the essential spectrum of N-body Hamiltonians](../unbounded-spectral-theory-and-hamiltonians/hvz-theorem-n-body-essential-spectrum.md)

## Expansion

Break this frontier umbrella node into: (1) Kato smoothness ($H$-smoothness) of $\langle A \rangle^{-s}$ ($s > 1/2$) derived from the Mourre limiting absorption principle; (2) two-body asymptotic completeness via Kato smoothness (or Enss's phase-space decomposition into incoming/outgoing parts); (3) induction on cluster size establishing the $N$-body Mourre estimate away from the closed countable set of thresholds $\mathcal{T}$ (the union of $\sigma_{\mathrm{pp}}(H^a_{\mathrm{int}})$ over $\#(a) \ge 2$); (4) Graf's / Sigal–Soffer's minimal-velocity and phase-space propagation estimates; and (5) existence and completeness of the asymptotic clustering / Deift–Simon wave operators.

## Sources

- I. M. Sigal and A. Soffer, "The N-particle scattering problem: asymptotic completeness for short-range systems", *Annals of Mathematics* 126 (1987), 35–108. https://doi.org/10.2307/1971345, Theorem 1.1 ($N$-body short-range asymptotic completeness via Mourre and propagation estimates).
- J. Dereziński and C. Gérard, *Scattering Theory of Classical and Quantum N-Particle Systems*, Texts and Monographs in Physics, Springer, 1997. https://doi.org/10.1007/978-3-662-03403-3, Chapter 4, §4.6 (two-body completeness) and Chapter 6, Theorem 6.6.1 ($N$-body short-range asymptotic completeness).
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2)., Chapter XI, §XI.6, Theorem XI.30 (Agmon–Kato–Kuroda two-body short-range completeness).
