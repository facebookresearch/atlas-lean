# Mucus volume balance in a bronchial generation

For real numbers $R'_A$, $R'_\mu$, $v'$, $R_A$, $R_\mu$, $v$, $E$ and $B$, the mucus volume of an airway is in **steady
balance** when its [net mucus volume rate](mucus-balance.md) vanishes:

$$2\pi\bigl(R'^2_A - R'^2_\mu\bigr)\, v' - \pi\bigl(R_A^2 - R_\mu^2\bigr)\, v - E + B = 0 .$$

The definition takes any real numbers. In the source's setting, a symmetric bronchial tree in which every airway of
generation $i$ divides into two airways of generation $i + 1$, the unprimed quantities belong to an airway of
generation $i$ and the primed ones to a daughter airway of generation $i + 1$: $R_A$ is the distance from the airway
axis to the interface between the periciliary layer and the mucus layer, $R_\mu$, with $0 < R_\mu < R_A$, the distance
from the axis to the interface between the mucus and the lumen, $v$ the mean mucus velocity due to ciliary beating,
$E$ the volume of water evaporated from the airway per unit time (averaged over a breath), and $B$ the net rate at
which all other mechanisms add mucus volume. The first term is then the mucus volume per unit time brought in by
ciliary transport from the two daughter airways and the second the volume leaving towards the parent.

## Remarks

The source's claims beyond the statement above. The reference models long-run volume as constant at rest under normal conditions without disease. In the thin-layer approximation one uses $\delta = R_A - R_\mu$ and replaces $R_A + R_\mu$ by $2R_E$ in each annular area factor (Eqs. 1–2), where $R_E$ is the distance from the axis to the interface between the epithelium and the periciliary layer. The left-hand side of Eq (2) is on [Thin Mucus Balance](thin-mucus-balance.md), and the error of Eq (2) under the steady balance is bounded on [Steady mucus balance and its thin-layer error](mucus-volume-balance.md).

## Sources

- C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New insights into the mechanisms controlling the bronchial mucus balance", *PLOS ONE* 13(6) (2018), e0199319, <https://doi.org/10.1371/journal.pone.0199319>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/>), section "Mucus balance in an airway", Equation (1) (balance for an airway of generation $i$ with daughter inflow, outflow, evaporation $E_i$ and other mechanisms $B_i$) and Equation (2) (thin-layer approximation $R_{\mu_i} \simeq R_{A_i} \simeq R_{E_i}$).
