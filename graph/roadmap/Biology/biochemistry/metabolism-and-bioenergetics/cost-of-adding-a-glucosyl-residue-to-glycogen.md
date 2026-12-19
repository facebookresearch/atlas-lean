# Cost of adding a glucosyl residue to glycogen

Adding one glucosyl residue to an existing glycogen chain through UDP-glucose costs one ATP equivalent from glucose 6-phosphate and two from free glucose: one UTP is consumed per residue and regenerated from ATP.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. Write $\mathrm{Glyc}_n$ for a glycogen chain of $n$ glucosyl residues that glycogen synthase can extend; the primer already exists, and its initiation by glycogenin is outside the boundary. The difference $\mathrm{Glyc}_{n+1}-\mathrm{Glyc}_n$ is treated as one reactant, the anhydroglucose residue, not a glucose molecule. Costs are in ATP equivalents as the sources count them ([ATP-equivalent bookkeeping](atp-equivalent-count-of-a-reaction.md)): a nucleoside triphosphate converted to its diphosphate costs one, and pyrophosphate hydrolysis costs nothing. Each listed step is printed by the cited sources.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | phosphoglucomutase | glucose 6-phosphate $\to$ glucose 1-phosphate |
| 2 | UDP-glucose pyrophosphorylase | glucose 1-phosphate $+$ UTP $\to$ UDP-glucose $+\ \mathrm{PP_i}$ |
| 3 | glycogen synthase | UDP-glucose $+\ \mathrm{Glyc}_n\to\mathrm{Glyc}_{n+1}+$ UDP |
| 4 | inorganic diphosphatase | $\mathrm{PP_i}+\mathrm{H_2O}\to2\,\mathrm P_{\mathrm i}$ |
| 5 | nucleoside-diphosphate kinase | UDP $+$ ATP $\to$ UTP $+$ ADP |

**Statement.** Steps 1–5 sum to

$$
\text{glucose 6-phosphate}+\mathrm{ATP}+\mathrm{H_2O}+\mathrm{Glyc}_n\longrightarrow\mathrm{Glyc}_{n+1}+\mathrm{ADP}+2\,\mathrm P_{\mathrm i}.
$$

1. From glucose 6-phosphate the cost is one ATP equivalent. Steps 1–3 alone sum to glucose 6-phosphate $+$ UTP $+\ \mathrm{Glyc}_n\to\mathrm{Glyc}_{n+1}+$ UDP $+\ \mathrm{PP_i}$, also one ATP equivalent: one UTP per residue, whether or not the pyrophosphate is hydrolyzed.
2. From free glucose, adding hexokinase (step 1 of glycolysis) gives glucose $+\ 2\,\mathrm{ATP}+\mathrm{H_2O}+\mathrm{Glyc}_n\to\mathrm{Glyc}_{n+1}+2\,\mathrm{ADP}+2\,\mathrm P_{\mathrm i}$, a cost of two ATP equivalents.
3. Branching enzyme moves a segment of an α-1,4 chain to a 6-position; it uses no nucleotide, so branching adds nothing to these counts.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* Steps 1–5 and branching are printed by the sources; the net reactions and their costs are the ordinary sums of the listed steps, computed here.

*Vector sum.* Glucose 1-phosphate, UDP-glucose, pyrophosphate, UDP and UTP cancel; the sum fixes every coefficient. The cost counts the diphosphates formed: one ADP in the net reaction, one UDP in steps 1–3, two ADP from glucose.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species (glucose, glucose 6-phosphate, ATP, ADP, phosphate and water as on the glycolysis page): glucose 1-phosphate $\mathrm{C_6H_{11}O_9P^{2-}}$ ($c=-13$), UTP $\mathrm{C_9H_{11}N_2O_{15}P_3^{4-}}$ ($c=-15$), UDP $\mathrm{C_9H_{11}N_2O_{12}P_2^{3-}}$ ($c=-14$), UDP-glucose $\mathrm{C_{15}H_{22}N_2O_{17}P_2^{2-}}$ ($c=-24$), pyrophosphate $\mathrm{HO_7P_2^{3-}}$ ($c=-4$), glucosyl residue (anhydroglucose) $\mathrm{C_6H_{10}O_5}$ ($c=-10$).

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.7.7.9, UTP $+$ α-D-glucose 1-phosphate $=$ diphosphate $+$ UDP-glucose (created 1961); EC 2.4.1.11, glycogen(starch) synthase, UDP-α-D-glucose $+\ [(1\to4)\text{-}\alpha\text{-D-glucosyl}]_n=$ UDP $+\ [(1\to4)\text{-}\alpha\text{-D-glucosyl}]_{n+1}$ (created 1961); EC 3.6.1.1, inorganic diphosphatase (created 1961, modified 2000 and 2018); EC 2.7.4.6, nucleoside-diphosphate kinase (created 1961).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", glycogen synthesis subsections "Steps" and "'Primer' requirements", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: phosphorylation to glucose 6-phosphate, isomerization to glucose 1-phosphate, UDP-glucose from UTP, glycogen synthase releasing UDP, the primer made by glycogenin, and branching enzyme.
- M. M. Adeva-Andany, M. González-Lucán, C. Donapetry-García, C. Fernández-Fernández and E. Ameneiros-Rodríguez, *Glycogen metabolism in humans*, BBA Clinical 5 (2016) 85–100, <https://doi.org/10.1016/j.bbacli.2016.02.001>, Sections 2.4 and 2.6: UDP-glucose and pyrophosphate formed from UTP and glucose 1-phosphate, and glycogen synthase transferring glycosyl residues from UDP-glucose with release of UDP.
