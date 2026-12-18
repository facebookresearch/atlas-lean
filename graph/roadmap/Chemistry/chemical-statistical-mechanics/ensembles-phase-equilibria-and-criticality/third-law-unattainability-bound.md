# Masanes-Oppenheim Unattainability Theorem

Any energy-conserving quantum cooling process that uses a reservoir of finite volume and a finite worst-case work cost leaves the cooled system at a strictly positive temperature, bounded below in terms of those resources. Hence absolute zero cannot be reached in finite time.

Let the system $\mathrm{S}$ have finite-dimensional Hilbert space and Hamiltonian $H_{\mathrm{S}}$ with ground-state degeneracy $g$, gap $\Delta > 0$ above the ground level and largest energy $J$. A cooling process consists of: a reservoir $\mathrm{B}$ of volume $V$ initially in its Gibbs state at inverse temperature $\beta_{\mathrm{B}} > 0$; a work-storage system $\mathrm{W}$ with continuous unbounded energy spectrum; an initial product state $\rho_{\mathrm{S}} \otimes \rho_{\mathrm{B}} \otimes \rho_{\mathrm{W}}$; and a global unitary $U$ that commutes with the total Hamiltonian $H_{\mathrm{S}} + H_{\mathrm{B}} + H_{\mathrm{W}}$ and with energy translations of $\mathrm{W}$. Let $w_{\max}$ be the largest amount of energy that $U$ can extract from $\mathrm{W}$, and assume the reservoir's microcanonical heat capacity is nonnegative at all energies. Then:

1. If $\rho_{\mathrm{S}}$ has full rank (for example, a Gibbs state of $H_{\mathrm{S}}$ at positive temperature), $V < \infty$ and $w_{\max} < \infty$, then the final reduced state of $\mathrm{S}$ is not supported on the ground space of $H_{\mathrm{S}}$; in particular it is not a zero-temperature state.
2. If the initial and final states of $\mathrm{S}$ are Gibbs states of $H_{\mathrm{S}}$, the final temperature satisfies $T_{\mathrm{f}} \ge F(V, w_{\max}) > 0$, where $F$ is an explicit function depending also on $g$, $\Delta$, $J$, $\beta_{\mathrm{B}}$ and the reservoir's entropy-energy relation, and decreasing in $V$ and $w_{\max}$.
3. For the extensive reservoir entropies considered in the source, which include electromagnetic radiation, if $V$ and $w_{\max}$ grow at most polynomially in the duration $t$ of the process, then there are constants $c, a > 0$ independent of $t$ with $T_{\mathrm{f}} \ge c \, t^{-a}$.

## Context

Nernst's unattainability principle, the third law of thermodynamics, constrains cryogenic chemistry and low-temperature spectroscopy, but for a century it lacked a derivation from first principles. This theorem derives it from quantum mechanics and gives a quantitative trade-off between achievable temperature and the time or resources invested.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reaching the ground space exactly would require mapping a full-rank initial state to a rank-deficient one, which an energy-conserving unitary can do only by moving the system's excess entropy into reservoir levels lying within the energy window available from the reservoir and the work storage. Counting those levels through the reservoir density of states $\Omega(E) = e^{S(E)}$, with $S$ sublinear because the heat capacity is nonnegative, bounds the achievable ground-state population, and translating that population into a temperature with the spectral data $g$, $\Delta$ and $J$ gives the bound $F$. The time version follows from the requirement that a machine operating for time $t$ can involve only a reservoir volume and work fluctuations growing at most polynomially in $t$. Prerequisites are energy-conserving unitaries on composite quantum systems, the reservoir microcanonical entropy and its concavity, majorisation or Renyi-divergence monotonicity for state transformations, and the explicit form of $F$ for the chosen reservoir entropy family.

## Sources

- [L. Masanes and J. Oppenheim, A general derivation and quantification of the third law of thermodynamics, Nat. Commun. 8 (2017) 14538](https://doi.org/10.1038/ncomms14538)
