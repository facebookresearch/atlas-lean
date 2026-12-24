# Langmuir isotherm from independent binding sites

For $N_s$ independent identical binding sites in grand-canonical equilibrium, the mean occupied fraction is $w/(1+w)$ with $w = e^{\beta(\epsilon_a+\mu)}$; with the chemical potential of a classical ideal gas at pressure $P$ this is the Langmuir isotherm $P/(P+P_0)$.

Let $N_s \ge 0$ be the number of distinguishable binding sites, each either empty or holding one molecule. A
configuration is $\sigma = (\sigma_1, \dots, \sigma_{N_s}) \in \{0,1\}^{N_s}$, with occupancy
$N(\sigma) = \sum_i \sigma_i$ and energy $E(\sigma) = -\epsilon_a N(\sigma)$, where $\epsilon_a > 0$ is the
binding energy of one site, so that a bound molecule lowers the energy. Let $k_B > 0$, $T > 0$, $\beta = 1/(k_BT)$ and $\mu \in \mathbb{R}$ (the chemical
potential), and let $\Xi_s$ and $p(\sigma)$ be the
[partition function](../canonical-ensemble-of-a-finite-system/partition-function.md) and the
[Boltzmann probabilities](../canonical-ensemble-of-a-finite-system/boltzmann-prob.md) of the effective energy
$E(\sigma) - \mu N(\sigma)$ at inverse temperature $\beta$:

$$
\Xi_s = \sum_{\sigma \in \{0,1\}^{N_s}} e^{-\beta(E(\sigma) - \mu N(\sigma))}, \qquad
p(\sigma) = \frac{e^{-\beta(E(\sigma) - \mu N(\sigma))}}{\Xi_s} .
$$

Put $w = e^{\beta(\epsilon_a + \mu)}$ and $\langle N \rangle = \sum_\sigma p(\sigma) N(\sigma)$. Then:

1. $\Xi_s = (1 + w)^{N_s}$.
2. If $N_s \ge 1$, the mean occupied fraction is

    $$
    f_a = \frac{\langle N \rangle}{N_s} = \frac{w}{1 + w} .
    $$

3. If $N_s \ge 1$, $P > 0$, $\lambda > 0$ and $\mu = k_BT \ln\big(P\lambda^3/(k_BT)\big)$, then, with
   $P_0 = (k_BT/\lambda^3)\, e^{-\epsilon_a/(k_BT)} > 0$,

    $$
    f_a = \frac{P}{P + P_0} = \frac{bP}{1 + bP}, \qquad b = \frac{1}{P_0},
    $$

    the [Langmuir isotherm](langmuir-isotherm.md) with affinity $b$. In particular $f_a = 1/2$ exactly when
    $P = P_0$.

For $N_s = 0$ the only configuration is the empty one, $\Xi_s = 1$ and $\langle N \rangle = 0$, so part 1 holds and
$f_a$ is not defined. In part 3, $\mu$ is the chemical potential of a classical ideal gas at pressure $P$ and
temperature $T$ whose molecules have thermal de Broglie wavelength $\lambda$; the statement takes this formula as a
hypothesis.

## Context

Graduate level. This statistical-mechanical derivation expresses the Langmuir affinity through the binding energy $\epsilon_a$ and the thermal wavelength $\lambda$; the [kinetic derivation](langmuir-isotherm-from-the-adsorption-desorption-rate-balance.md) obtains the same coverage law from a rate balance.

## Depends on

- [Partition function of a finite system](../canonical-ensemble-of-a-finite-system/partition-function.md): $\Xi_s$ is the partition function of the effective energy $E - \mu N$
- [Boltzmann probability of a state](../canonical-ensemble-of-a-finite-system/boltzmann-prob.md): the weights $p(\sigma)$ defining $\langle N \rangle$
- [Langmuir isotherm](langmuir-isotherm.md): the coverage $bP/(1+bP)$ in part 3

## Proof depends on

- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): with modes $\{1, \dots, N_s\}$ all of energy $-\epsilon_a$, its parts 1 and 3 give $\Xi_s = (1+w)^{N_s}$ and $\langle N \rangle = N_s/(e^{-\beta(\epsilon_a+\mu)} + 1) = N_s w/(1+w)$

## Expansion

Since $E(\sigma) - \mu N(\sigma) = -(\epsilon_a + \mu)\sum_i \sigma_i$, each weight is $\prod_i w^{\sigma_i}$, so the sum
over $\{0,1\}^{N_s}$ factorizes into $(1+w)^{N_s}$, and under $p$ each site is occupied with probability $w/(1+w)$;
this is the Fermi–Dirac occupation with every mode energy equal to $-\epsilon_a$. For part 3, the hypothesis on $\mu$
gives $w = e^{\epsilon_a/(k_BT)}\,P\lambda^3/(k_BT) = P/P_0$, and $w/(1+w) = P/(P+P_0)$; the function
$P \mapsto P/(P+P_0)$ is strictly increasing on $P > 0$ and takes the value $1/2$ at $P_0$.

## Remarks

The source's claims beyond the statement above. The source writes the grand potential $-k_BT\ln\Xi_s = -N_sk_BT\ln(1+w)$
and obtains the mean number of bound molecules as minus its derivative in $\mu$; it derives the chemical potential of
part 3 for the gas from the ideal-gas partition function of its preceding lecture and the ideal-gas law, and sets the
chemical potentials of bound and free molecules equal at equilibrium; and it notes that the half-coverage pressure
$P_0$ determines $\epsilon_a$ when $\lambda$ is known (Lecture 7, section "The Langmuir Isotherm").

## Sources

- R. van Lehn, M. Gebbie and R. K. Cersonsky, *Advanced Thermodynamics for Chemical Engineers*, online course notes (CBE 710, Fall 2023, © 2023), version of commit 59e2305b24c83a45f415dd205def83f8f9972daa of the notes' source repository (committed 29 April 2024), Lecture 7 (file lecture_files/Lecture7.md), "Application of independent subsystems: the Langmuir isotherm", section "The Langmuir Isotherm": the factorization $\Xi_s = \xi_s^{N_s}$ over distinguishable sites, the single-site sum $\xi_s = 1 + e^{\epsilon_a\beta}e^{\mu_a\beta}$, the occupied fraction $f_a = e^{\epsilon_a\beta}e^{\mu_a\beta}/(1 + e^{\epsilon_a\beta}e^{\mu_a\beta})$, the ideal-gas chemical potential $k_BT\ln(P\lambda^3/k_BT)$, the result $f_a = P/(P+P_0)$ with $P_0 = (k_BT/\lambda^3)e^{-\epsilon_a/k_BT}$, and $f_a = 1/2$ at $P = P_0$, [cersonsky-lab.github.io](https://cersonsky-lab.github.io/cbe710-notes-f2023/lecture_files/Lecture7.html); source at that commit: [github.com](https://github.com/cersonsky-lab/cbe710-notes-f2023/blob/59e2305b24c83a45f415dd205def83f8f9972daa/lecture_files/Lecture7.md).
