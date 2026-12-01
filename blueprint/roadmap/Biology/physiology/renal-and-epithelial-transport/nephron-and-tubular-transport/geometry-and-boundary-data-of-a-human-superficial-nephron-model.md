# Geometry and boundary data of a human superficial nephron model

This calibrated model defines a human superficial nephron with 15 solutes. This page states its geometry, its
collecting-duct coalescence data and its boundary data.

**Geometry.** The medulla is 17 mm long: 5 mm outer and 12 mm inner medulla. The segments are:

| Segment | Length (cm) | Luminal diameter (μm) |
| --- | --- | --- |
| Proximal tubule | 1.7 | 37 |
| Descending limb | 0.32 | 26 |
| Medullary thick ascending limb | 0.5 | 26 |
| Cortical thick ascending limb | 0.5 | 26 |
| Distal convoluted tubule | 0.2 | 20 |
| Connecting tubule | 0.4 | 24 |
| Cortical collecting duct | 0.4 | 45 |
| Outer-medullary collecting duct | 0.5 | 45 |
| Inner-medullary collecting duct | 1.2 | 50 |

**Coalescence.** In the connecting tubule (CNT) and the inner-medullary collecting duct (IMCD), the flows are scaled
by the tubule population.
- In the connecting tubule, the fraction of tubules remaining at distance $x$ from the entrance is
  $\omega^{CNT}(x) = 2^{-3.32\,x/L^{CNT}}$ for $0 \le x \le L^{CNT}$, where $L^{CNT} > 0$ is the CNT length.
- In the inner-medullary collecting duct, the number of ducts per nephron is
  $\omega^{IMCD}(x) = 0.1\,(1 - 0.95\,(x/L^{IMCD})^2)\,e^{-2.75\,x/L^{IMCD}}$ for $0 \le x \le L^{IMCD}$, with $L^{IMCD} > 0$.
- Ten connecting tubules join each cortical collecting duct (CCD): $Q^{CCD} = 10\,Q^{CNT}$ and
  $Q^{CCD}C^{CCD}_{k} = 10\,Q^{CNT} C^{CNT}_{k}$.

**Boundary data.** The single-nephron filtration rate is 100 nl/min and the proximal inflow pressure is 21 mmHg.
Tubular fluid entering the proximal tubule has the cortical interstitial composition without protein. Interstitial
concentrations (mM) are prescribed at three levels and vary linearly in between; the cortex is homogeneous except for
ammonia:

| Solute | Cortex | Outer–inner medullary boundary | Papillary tip |
| --- | --- | --- | --- |
| Na⁺ | 140.0 | 299.0 | 239.0 |
| K⁺ | 4.0 | 8.0 | 15.0 |
| Cl⁻ | 100.0 | 280.4 | 236.5 |
| HCO₃⁻ | 25.0 | 25.0 | 25.0 |
| H₂CO₃ | 4.41 × 10⁻³ | 4.41 × 10⁻³ | 4.41 × 10⁻³ |
| CO₂ | 1.45 | 1.45 | 1.45 |
| HPO₄²⁻ + H₂PO₄⁻ | 1.45 | 1.45 | 1.45 |
| urea | 5.0 | 60.0 | 200 |
| NH₃ + NH₄⁺ | 1.0 | 3.9 | 8.95 |
| HCO₂⁻ + H₂CO₂ | 1.0 | 1.0 | 1.0 |
| glucose | 5.0 | 6.25 | 7.5 |
| protein | 2.0 | 2.0 | 2.0 |
| pH | 7.4 | 7.4 | 7.3 |

Transporter densities and permeabilities are the rat values except where the source states human-specific changes.

## Depends on

None.

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the article's original JATS. It uses the display
equations (19)–(22), read as MathML trees, and Tables 1–2. From the Model and parameter text it uses the
medullary lengths, the 15 solutes, the single-nephron filtration rate and inflow pressure, the linear interstitial
profiles with a homogeneous cortex except for ammonia, the protein-free inflow, and the rat-value default.

**Luminal conservation laws (held).** These are Eqs. (11)–(12) and their coalescing forms (17)–(18). The source writes
$dQ_i/dx = \hat J^i_{v,L}$, with $\hat J^i_{v,L} \equiv J^i_{v,LC} + J^i_{v,LP}$. That sum consists of the fluxes from the
lumen to the cell and to the paracellular space, while the equation adds it to the luminal flow. The cached source does
not settle the sign, so these laws are not stated here.

The source's segment table labels the three collecting-duct segments "connecting duct" and gives lengths in "cn". Its
interstitial table writes H₂CO₃ with a charge. Its abbreviations CCD, OMCD and IMCD, together with the stated units,
settle these readings, which are used above. The buffer-equilibrium formula carries the same unsettled sign as in the
rat framework. The transport laws are not stated here. Urine composition and inhibitor responses are simulations.

## Sources

- A. T. Layton and H. E. Layton, "A computational model of epithelial solute and water transport along a human
  nephron", *PLoS Computational Biology* 15(2), e1006108 (2019), <https://doi.org/10.1371/journal.pcbi.1006108>; PubMed
  Central version PMC6405173: original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (201,957 bytes,
  sha256 1f0ced4fa84138323d0178aa2656dc250440188507a317cefd97812b753da756), Model equations (19)–(22),
  Model parameters, Tables 1–2.
