# Steady mucus balance and its thin-layer error

In a symmetric bronchial tree where every
airway of generation `i` divides into two airways of generation `i + 1`, let `R_A(i)` be the
distance from the airway axis to the interface between the periciliary layer and the mucus
layer, `R_μ(i)` (with `0 < R_μ(i) < R_A(i)`) the distance from the axis to the interface between
the mucus and the lumen, `v(i)` the mean mucus velocity due to ciliary beating, `E(i)` the volume
of water evaporated per unit time (averaged over a breath), and `B(i)` the net rate at which all
other mechanisms add mucus volume. Let `V(t)` be the mucus volume of such an airway at time `t`.
If the rate of change of `V` is the daughter inflow `2π (R_A(i+1)² − R_μ(i+1)²) v(i+1)` minus
the parent outflow `π (R_A(i)² − R_μ(i)²) v(i)`, minus `E(i)`, plus `B(i)` (mucus
conservation), and `V` is constant, then the steady balance of Equation (1) holds:
`2π (R_A(i+1)² − R_μ(i+1)²) v(i+1) − π (R_A(i)² − R_μ(i)²) v(i) − E(i) + B(i) = 0`.

Let `δ(i) = R_A(i) − R_μ(i)` be the mucus thickness and `R_E(i) ≥ R_A(i)` the epithelial radius,
and write `c(i) = 2δ(i)(R_E(i) − R_A(i)) + δ(i)²`. Then the thin-layer balance of Equation (2),
`4π R_E(i+1) δ(i+1) v(i+1) − 2π R_E(i) δ(i) v(i) − E(i) + B(i)`, equals
`2π v(i+1) c(i+1) − π v(i) c(i)` exactly, and its absolute value is at most
`2π |v(i+1)| c(i+1) + π |v(i)| c(i)`; each `c` vanishes to second order as the layers thin.
The source approximates Equation (1) by Equation (2) when the layers are thin compared with
`R_E`; exact annular-area identifications are not used, as they would force the mid-layer
radius `R_E = (R_A + R_μ)/2 < R_A`, contrary to `R_A ≤ R_E`.

## Sources

- C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New insights into the mechanisms controlling the bronchial mucus balance", PLOS ONE 13(6) (2018), e0199319, https://doi.org/10.1371/journal.pone.0199319; published version (open access; PubMed Central https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/), section "Mucus balance in an airway", Equation (1) (balance for an airway of generation `i` with daughter inflow, outflow, evaporation `E(i)` and other mechanisms `B(i)`) and Equation (2) (thin-layer approximation `R_μ ≃ R_A ≃ R_E`).
