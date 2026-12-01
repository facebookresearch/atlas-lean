# Hai–Murphy latch-state model

The **latch-state model** describes smooth-muscle myosin heads in four states:

- $A$: unattached and de-phosphorylated;
- $B$: unattached and phosphorylated;
- $C$: attached and phosphorylated;
- $D$: attached and de-phosphorylated (the latch state).

Their fractions $n_A, n_B, n_C, n_D \ge 0$, with $n_A + n_B + n_C + n_D = 1$, evolve by the linear system

$$\frac{d}{dt} \begin{pmatrix} n_A \\ n_B \\ n_C \\ n_D \end{pmatrix} = \begin{pmatrix} -k_1 & k_2 & 0 & k_7 \\ k_1 & -(k_2 + k_3) & k_4 & 0 \\ 0 & k_3 & -(k_4 + k_5) & k_6 \\ 0 & 0 & k_5 & -(k_6 + k_7) \end{pmatrix} \begin{pmatrix} n_A \\ n_B \\ n_C \\ n_D \end{pmatrix}$$

with rate constants $k_1, \dots, k_7$. The
phosphorylation rate $k_1$ is set by the calcium-driven myosin light chain kinase. Phosphorylation of attached heads
proceeds at the same rate, $k_6 = k_1$, and de-phosphorylation is equally fast in the attached and detached states,
$k_5 = k_2$.

Under these equalities, every steady state satisfies

$$k_1 = \frac{k_2 (n_B + n_C)}{n_A + n_D} = \frac{k_2 \, \mathrm{Phos}}{1 - \mathrm{Phos}}, \qquad \mathrm{Phos} = n_B + n_C,$$

whenever $n_A + n_D > 0$. This relates the kinase rate to the measured fraction of phosphorylated myosin.

## Depends on

## Proof depends on

## Sources

- S.-I. Murtada, M. Kroon and G. A. Holzapfel, "Modeling the dispersion effects of contractile fibers in smooth muscles", *Journal of the Mechanics and Physics of Solids* 58 (2010), 2065–2082, <https://doi.org/10.1016/j.jmps.2010.09.003>. Read in the published article PDF in the authors' institutional repository, rendered as page images (journal pages 2066–2068): Section 2, the four states, the system (1) with its constraint and the rate equalities $k_6 = k_1$ and $k_5 = k_2$, and the steady-state relation (2).

    The source writes the steady-state relation without stating the proviso $n_A + n_D > 0$ under which its quotient is defined; this page states it.
- C.-M. Hai and R. A. Murphy, "Cross-bridge phosphorylation and regulation of latch state in smooth muscle", *American Journal of Physiology – Cell Physiology* 254 (1988), C99–C106, <https://doi.org/10.1152/ajpcell.1988.254.1.c99>, the origin of the latch-state model, cited by the source above.
