# Nonsequential two-site phosphorylation network

A substrate with two phosphorylation sites has four phosphoforms $S_{00}, S_{01}, S_{10}, S_{11}$, labeled by bit strings of length two, with bit $1$ marking a phosphorylated site. A kinase $E$ and a phosphatase $F$ modify the sites in any order. Each enzyme $X \in \{E, F\}$ acts on a substrate $S_u$ through a single enzyme–substrate complex $X S_u$, formed reversibly and broken down irreversibly to product, with one catalytic rate constant for each product $S_v$:

$$X + S_u \underset{b^X_u}{\overset{a^X_u}{\rightleftharpoons}} X S_u \xrightarrow{\;c^X_{u,v}\;} X + S_v,$$

where $a$, $b$ and $c$ stand for association, breakup and catalysis. For $X = E$ the product $S_v$ has more phosphorylated sites than $S_u$, and for $X = F$ fewer.

- **Distributive enzymes.** An enzyme is distributive when $u$ and $v$ differ in a single bit. With both enzymes distributive there are four phosphorylations by $E$, namely $S_{00} \to S_{01}$, $S_{00} \to S_{10}$, $S_{01} \to S_{11}$ and $S_{10} \to S_{11}$, and four dephosphorylations by $F$, the reverse conversions. The network has 12 species (the four phosphoforms; the six enzyme–substrate complexes $E S_{00}$, $E S_{01}$, $E S_{10}$, $F S_{11}$, $F S_{01}$, $F S_{10}$; and the two free enzymes) and 20 rate constants.
- **Processive steps.** If $E$ is processive, there is an additional phosphorylation taking $S_{00}$ to $S_{11}$; if $F$ is processive, an additional dephosphorylation taking $S_{11}$ to $S_{00}$. Each processive enzyme adds one rate constant, a further catalytic constant of the complex $E S_{00}$ or $F S_{11}$.

ATP, ADP and inorganic phosphate are held at constant levels by a process that is not modeled, and the kinetics are mass action. The three totals (substrate, kinase and phosphatase) vanish on the stoichiometric subspace and therefore have zero instantaneous rate of change under the mass-action vector field for all real rate constants and all real concentration vectors (physical models take positive rate constants and nonnegative concentrations).

The source's main result, a planarity invariant of the steady-state phosphoform concentrations, is not stated here.

## Expansion

Statement prerequisites:

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Sources

- Arjun Kumar Manrai and Jeremy Gunawardena, "The geometry of multisite phosphorylation", *Biophysical Journal* 95(12) (2008), 5533–5543, <https://doi.org/10.1529/biophysj.108.140632>. Cited from the published article's open-access text in PubMed Central (PMC2599844): the legend of Fig. 1 and the section "The nonsequential model".
