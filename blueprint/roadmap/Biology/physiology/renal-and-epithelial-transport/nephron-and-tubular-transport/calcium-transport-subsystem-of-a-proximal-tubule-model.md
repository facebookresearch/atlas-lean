# Calcium transport subsystem of a proximal tubule model

This subsystem describes steady calcium handling along a proximal tubule with four compartments: lumen $L$, cell $C$,
lateral intercellular space $I$ and peritubular fluid $P$. The luminal flow $F_V(x)$, the volume fluxes, the electric
potentials $\Psi$ and the peritubular concentrations are inputs, computed by the full water and multi-solute model. With
$S^{NM}$ the interface area per unit length and $J^{NM}_{Ca}$ the calcium flux from $N$ to $M$, the luminal balance and the
steady cell and interspace balances are

$$\frac{d}{dx}\bigl(F_V C^L_{Ca}\bigr) = S^{IL} J^{IL}_{Ca} + S^{CL} J^{CL}_{Ca}, \qquad
0 = \sum_{N} S^{NM} J^{NM}_{Ca} \quad (M = C, I) .$$

The calcium flux from the lumen into compartment $M \in \{C, I\}$ combines solvent drag and Goldman electrodiffusion.
With volume flux $J_V$, reflection coefficient $\sigma_{Ca}$ and permeability $P_{Ca}$ of the interface,

$$J^{LM}_{Ca} = J^{LM}_V\,\bigl(1 - \sigma^{LM}_{Ca}\bigr)\,\bar C_{Ca} + P^{LM}_{Ca}\,\zeta^{LM}_{Ca}\,
\frac{C^L_{Ca} - C^M_{Ca}\, e^{-\zeta^{LM}_{Ca}}}{1 - e^{-\zeta^{LM}_{Ca}}},$$

$$\bar C_{Ca} = \frac{C^L_{Ca} - C^M_{Ca}}{\ln C^L_{Ca} - \ln C^M_{Ca}}, \qquad
\zeta^{LM}_{Ca} = \frac{z_{Ca} F}{RT}\,\bigl(\Psi^L - \Psi^M\bigr),$$

The source gives this law for the lumen-to-cell and lumen-to-interspace fluxes; fluxes across the other interfaces are not
stated here. The page states these laws for positive concentrations with
$C^L_{Ca} \ne C^M_{Ca}$ and $\zeta^{LM}_{Ca} \ne 0$, where the log-mean and the electrodiffusive quotient are defined. The
source is silent on the limiting cases; this page takes $F,R,T>0$ as physical-parameter domain restrictions. As $C^M_{Ca} \to C^L_{Ca}$ the log-mean tends to the common value, and as
$\zeta \to 0$ the factor $\zeta\,(C^L_{Ca} - C^M_{Ca} e^{-\zeta})/(1 - e^{-\zeta})$ tends to $C^L_{Ca} - C^M_{Ca}$ (derived). Those limits are not used here. The reflection coefficient is $1$ for cell membranes, so no calcium is
dragged across them. The cell extrudes calcium only through a plasma-membrane Ca²⁺-ATPase, with Michaelis–Menten flux

$$J^{PMCA}_{Ca} = J^{PMCA}_{\max}\,\frac{C^C_{Ca}}{C^C_{Ca} + K^{PMCA}_m}, \qquad K^{PMCA}_m > 0 .$$

At steady state, the release of calcium from stores and binding to cytosolic buffers contribute nothing to the cell
balance.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the article's original JATS. Display equations (1)–(4)
were read as MathML trees, together with the Model description text:
- the four compartments;
- the surface areas per unit length;
- the reflection coefficients 1 (cell membranes), 0.89 (tight junction) and 0 (basement membrane);
- PMCA as the only extrusion pathway;
- the zero steady-state store and buffer terms.

Treating the flows, potentials and peritubular concentrations as inputs is this page's own decomposition. The source
solves them with its full model of water and 16 solutes.

The source writes the exponential in the numerator as $e^{-\zeta_{Ca}}$; its definition of $\zeta^{LM}_{Ca}$ settles the
superscript. The water and other-solute transport of the host proximal-tubule model is taken from the authors' earlier
models and is not stated here. Na–PO₄ cotransporter fluxes use a nonequilibrium-thermodynamic law not given in the text.
Calcium reabsorption results are simulations.

## Sources

- A. Edwards and O. Bonny, "A model of calcium transport and regulation in the proximal tubule", *American Journal of
  Physiology – Renal Physiology* 315(4), F942–F953 (2018), <https://doi.org/10.1152/ajprenal.00129.2018>. The page uses the
  publisher-deposited PubMed Central version PMC6230728: original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (186,116 bytes, sha256 31db48891de8aa62849bdad053ec2cad1ccbc7167fd16a528d059b16e852b344), Model
  description, Eqs. (1)–(4).
