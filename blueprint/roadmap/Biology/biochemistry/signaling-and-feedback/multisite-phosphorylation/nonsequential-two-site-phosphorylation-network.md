# Nonsequential two-site phosphorylation network

A substrate with two phosphorylation sites has four phosphoforms $S_{00}, S_{01}, S_{10}, S_{11}$, labeled by bit strings, with bit $1$ marking a phosphorylated site. A kinase $E$ and a phosphatase $F$ modify the sites in any order. Each enzyme $X \in \{E, F\}$ acts on a substrate $S_u$ through a single enzyme–substrate complex $X S_u$:

$$X + S_u \underset{b^X_u}{\overset{a^X_u}{\rightleftharpoons}} X S_u \xrightarrow{\;c^X_{u,v}\;} X + S_v,$$

with one catalytic rate constant for each product $S_v$.

- **Distributive enzymes.** $E$ acts on $S_{00}$ (products $S_{01}$ and $S_{10}$), on $S_{01}$ and on $S_{10}$ (product $S_{11}$ in both cases). $F$ acts on $S_{11}$ (products $S_{01}$ and $S_{10}$), on $S_{01}$ and on $S_{10}$ (product $S_{00}$ in both cases). The network has 12 species (four phosphoforms, six complexes and two free enzymes) and 20 positive rate constants.
- **Processive steps.** If the kinase is processive, the complex $E S_{00}$ also yields $S_{11}$ directly, with one extra catalytic constant $c^E_{00,11}$. If the phosphatase is processive, $F S_{11}$ also yields $S_{00}$, with constant $c^F_{11,00}$.

ATP, ADP and inorganic phosphate are assumed to be maintained at constant levels by a process that is not modeled, and the total amounts of substrate and of each enzyme are conserved. Setting the mass-action rate of change of each complex to zero gives $a^X_u [X][S_u] = \bigl(b^X_u + \sum_v c^X_{u,v}\bigr)[X S_u]$, so at steady state $[X S_u] = [X][S_u] / K^X_u$ with $K^X_u = \bigl(b^X_u + \sum_v c^X_{u,v}\bigr) / a^X_u$. This is a direct consequence of the reactions above under mass action, derived here; it does not rely on the source's displayed equations.

The source's main result, an algebraic invariant of the steady-state phosphoform concentrations, is not stated here. The article says its coefficients are computed in an accompanying Mathematica notebook, which was not read; without them it is open whether they vanish simultaneously at particular positive rate constants.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Sources

- Arjun Kumar Manrai and Jeremy Gunawardena, "The geometry of multisite phosphorylation", *Biophysical Journal* 95(12) (2008), 5533–5543, <https://doi.org/10.1529/biophysj.108.140632>. Open-access text of the published article (PMC): the Fig. 1 legend text (each enzyme X = E, F acts through the standard mechanism; v has more bits than u for E and fewer for F; u and v differ in one bit for a distributive enzyme; a for association, b for breakup, c for catalysis) and the text of section "The nonsequential model" (four phosphorylations by E and four dephosphorylations by F when both are distributive, the processive steps S00→S11 and S11→S00, a single enzyme–substrate complex with a catalytic rate for each product, rate constants with a superscript for the enzyme, a subscript for the substrate bit string and a second product subscript on catalytic constants, 12 species and 20 parameters). The article's displayed equations (4)–(5) and its Fig. 1 image are not relied on.
