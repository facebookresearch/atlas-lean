# Zimm–Bragg model of the helix–coil transition

The Zimm–Bragg model treats a finite chain of $n$ segments, each in a coil ($C$) or helical ($H$) state, assigning statistical weight $s^{n_H}\sigma^{\nu_H}$ to a configuration with $n_H$ helical segments arranged in $\nu_H$ maximal helical stretches, with transfer matrix $M = \begin{pmatrix} 1 & \sigma s \\ 1 & s \end{pmatrix}$.

**Definition.** Fix a chain length $n \ge 1$ and positive parameters $s > 0$ (helical propagation weight) and $\sigma > 0$ (helical nucleation weight). A **configuration** is a word $w = (w_1, \dots, w_n) \in \{C, H\}^n$. Define:

1. its **helical segment count**

    $$
    n_H(w) = \big|\{j \in \{1, \dots, n\} : w_j = H\}\big|;
    $$

2. its **number of maximal helical stretches** (runs of consecutive $H$ segments)

    $$
    \nu_H(w) = \big|\{j \in \{1, \dots, n\} : w_j = H \text{ and } (j = 1 \text{ or } w_{j-1} = C)\}\big|.
    $$

The **statistical weight** of $w$ is $s^{n_H(w)} \sigma^{\nu_H(w)}$ (so the all-coil configuration $C^n$ has weight $1$). The **conformational partition function** is the polynomial in $s$ and $\sigma$

$$
q(n; s, \sigma) = \sum_{w \in \{C, H\}^n} s^{n_H(w)} \sigma^{\nu_H(w)},
$$

and the **fractional helicity** is the ensemble mean of $n_H / n$:

$$
\theta_H(n; s, \sigma) = \frac{\langle n_H \rangle}{n} = \frac{1}{n\,q(n; s, \sigma)} \sum_{w \in \{C, H\}^n} n_H(w)\,s^{n_H(w)}\sigma^{\nu_H(w)} = \frac{s}{n}\,\frac{\partial \ln q(n; s, \sigma)}{\partial s},
$$

with $\sigma$ held fixed in the derivative. With states ordered $(C, H)$, the **Zimm–Bragg transfer matrix** is

$$
M(s, \sigma) = \begin{pmatrix} 1 & \sigma s \\ 1 & s \end{pmatrix},
$$

where $M_{ab}$ is the weight factor for appending a segment in state $b$ after a segment in state $a$ (with a virtual initial coil preceding site $1$). In the thermodynamic parameterization at temperature $T > 0$, $s = e^{-\Delta G_{HC}/(R T)}$ and $\sigma = e^{-\Delta G_{\mathrm{nuc}}/(R T)}$ (equivalently with molecular free energies and $k_B T$).

## Depends on

- [Partition function of a finite system](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)

## Proof depends on

- [Mean occupancy as a logarithmic derivative of the binding polynomial](../cooperativity-and-allostery/mean-occupancy-as-logarithmic-derivative.md)

## Sources

- J. Seelig and A. Seelig, "Protein Unfolding—Thermodynamic Perspectives and Unfolding Models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.2.2. Statistical-Mechanical Models", part (c), Eq. (29) (Zimm–Bragg transfer matrix and open-boundary partition function).
- J. Schreck and J.-M. Yuan, "Statistical Mechanical Treatments of Protein Amyloid Formation", *International Journal of Molecular Sciences* 14(9) (2013), 17420–17452, <https://doi.org/10.3390/ijms140917420> (PMC3794734): section "3.1. Partition Function for Helix-Coil Transitions in Proteins", Table 1 and Eqs. (2)–(3) (nearest-neighbor pair weights $cc, hc \mapsto 1$, $ch \mapsto \sigma s$, $hh \mapsto s$, and transfer matrix), and section "3.2. Thermodynamic Properties of Proteins", Eq. (6) (helicity logarithmic derivative normalized by chain length $N_H = n$).
- A. Tokmakoff, *Concepts in Biophysical Chemistry* (graduate lecture notes, page modified 2025-02-11), Section 18.1 "Helix–Coil Transition" (<https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/05:_Cooperativity/18:_Cooperativity/18.01:_HelixCoil_Transition>): subsections "Cooperative Zimm–Bragg Model" (weights $s^{n_H}\sigma^{\nu_H}$) and "Multiple stretches" (transfer matrix $M$ in $(C, H)$ order and helicity formula).
