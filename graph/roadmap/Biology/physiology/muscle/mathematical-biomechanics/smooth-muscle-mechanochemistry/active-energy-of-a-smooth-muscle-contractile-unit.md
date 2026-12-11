# Active energy of a smooth-muscle contractile unit

A smooth-muscle contractile unit consists of two thin filaments and one thick filament. The filament overlap $L_m$ is
taken to be constant during contraction, and the crossbridges are spaced a distance $h$ apart on the thick filament.
The unit has reference length $L$, and the constants $L$, $L_m$, $h$ and, below, $N_f$ and $E_f$ are positive. Its current length is $l = L - 2r$ with $2r = u_{rs} - u_{cb}$, where $u_{rs}$
is the relative sliding of the filaments, taken positive for contraction, and $u_{cb}$ is the elastic elongation of the crossbridges, taken positive for extension.
The stretch of the unit is

$$\lambda_f = \frac{l}{L} = \frac{L - u_{rs} + u_{cb}}{L} .$$

Let $P_f$ be the averaged first Piola–Kirchhoff stress, $N_f$ the number of units per unit reference area, and
$E_f$ the common stiffness of a load-bearing crossbridge. The load-bearing crossbridges are those in the attached states
$C$ and $D$ of the [latch-state model](hai-murphy-latch-state-model.md). On this page $n_C + n_D > 0$. Their elongation is

$$u_{cb} = \frac{2 P_f / N_f}{(n_C + n_D) \dfrac{L_m}{h} E_f},$$

so the active stress is

$$P_f = \mu_a (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr), \qquad \mu_a = \frac{L L_m E_f N_f}{2h}, \qquad \overline{u}_{rs} = \frac{u_{rs}}{L},$$

with $\overline{u}_{rs}$ an internal contraction variable. With $n_C$, $n_D$ and $\overline{u}_{rs}$ held fixed, the energy stored in the
contractile fibres is

$$\Psi_a = \int P_f \, d\lambda_f = \frac{\mu_a}{2} (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr)^2 .$$

## Depends on

- [Hai–Murphy latch-state model](hai-murphy-latch-state-model.md), for the attached fractions $n_C$ and $n_D$

## Proof depends on

## Sources

- S.-I. Murtada, M. Kroon and G. A. Holzapfel, "Modeling the dispersion effects of contractile fibers in smooth muscles", *Journal of the Mechanics and Physics of Solids* 58 (2010), 2065–2082, <https://doi.org/10.1016/j.jmps.2010.09.003>, pp. 2066–2068: Section 3.1, equations (4)–(8), with (6) including its factor 2 as printed, with Figure 3 for the geometry of the unit and the split (3) of the energy into active and passive parts. That section reviews the authors' earlier model of a contractile unit, which this page states; it is background to the paper's own contribution. The positivity conditions are this page's.

    The model's extension to contractile units dispersed about a mean direction, which is the paper's main topic, and its evolution law for $\overline{u}_{rs}$ are not stated here.
