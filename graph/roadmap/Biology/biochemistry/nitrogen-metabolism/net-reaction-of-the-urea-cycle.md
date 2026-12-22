# Net reaction of the urea cycle

One turn of the urea cycle converts one ammonia, one bicarbonate and the amino group of one aspartate into one urea, releasing the carbon skeleton of aspartate as fumarate. It consumes three ATP but costs four ATP equivalents, since one ATP is cleaved to AMP and pyrophosphate.

**Setting.** As for the [net reaction of glycolysis](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged, so the exchange of ornithine and citrulline across the mitochondrial membrane contributes no net reaction. Ammonia denotes the reactant whose species are ammonia and ammonium; bicarbonate the reactant whose species are carbonic acid, hydrogen carbonate and carbonate; carbon dioxide the molecule $\mathrm{CO_2}$(aq) alone. The fate of fumarate and the source of ammonia are outside the boundary. Costs are in ATP equivalents as the sources count them ([ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)): ATP to ADP costs one, ATP to AMP costs two. Each listed step is printed by the cited sources.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | carbamoyl-phosphate synthase (ammonia) | bicarbonate $+$ ammonia $+\ 2\,\mathrm{ATP}\to$ carbamoyl phosphate $+\ 2\,\mathrm{ADP}+\mathrm P_{\mathrm i}$ |
| 2 | ornithine transcarbamoylase | ornithine $+$ carbamoyl phosphate $\to$ citrulline $+\ \mathrm P_{\mathrm i}$ |
| 3 | argininosuccinate synthase | citrulline $+$ aspartate $+$ ATP $\to$ argininosuccinate $+$ AMP $+\ \mathrm{PP_i}$ |
| 4 | argininosuccinate lyase | argininosuccinate $\to$ arginine $+$ fumarate |
| 5 | arginase | arginine $+\ \mathrm{H_2O}\to$ ornithine $+$ urea |

**Statement.** The sum of steps 1–5 is

$$
\text{bicarbonate}+\text{ammonia}+3\,\mathrm{ATP}+\text{aspartate}+\mathrm{H_2O}\longrightarrow\text{urea}+2\,\mathrm{ADP}+\mathrm{AMP}+2\,\mathrm P_{\mathrm i}+\mathrm{PP_i}+\text{fumarate}.
$$

1. Three ATP are consumed, at a cost of four ATP equivalents. Four phosphoanhydride bonds are broken when the hydrolysis $\mathrm{PP_i}+\mathrm{H_2O}\to2\,\mathrm P_{\mathrm i}$ is included in the boundary (two at step 1, one at step 3, one in the pyrophosphate), three without it; the cost is four either way.
2. The two nitrogen atoms of urea come from different donors: one from ammonia through carbamoyl phosphate, the other from the amino group of aspartate through argininosuccinate and arginine. The carbon of urea comes from bicarbonate.
3. Ornithine is regenerated and does not appear in the net reaction; the four carbons of aspartate leave as fumarate.
4. Adding the carbonic anhydrase reaction carbon dioxide $+\ \mathrm{H_2O}\to$ bicarbonate writes the same turn with carbon dioxide and two water on the left.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* Steps 1 and 3 are the IUBMB reactions; steps 2, 4 and 5 and the overall reaction are printed by Judge and Dodd, and the nitrogen and carbon sources and the count of 4 ATP by Ahern. Judge and Dodd print step 1 with two phosphate, which does not balance phosphorus; the one-phosphate form is the IUBMB reaction and the one their overall reaction implies. They print the overall reaction with carbon dioxide and one water, which balances when that carbon dioxide is read as bicarbonate, as here. The bicarbonate net is the ordinary sum of the listed steps, computed here.

*Vector sum.* Carbamoyl phosphate, citrulline, argininosuccinate, arginine and ornithine cancel; the sum fixes every coefficient. The cost counts two ADP and one AMP, $2+2\cdot1=4$. Part 2 follows the atoms step by step as the sources describe, which the reaction vectors alone do not determine. Part 4 adds the balanced carbonic anhydrase vector.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species (ATP, ADP, phosphate and water as on the glycolysis page, fumarate as on the citric-acid-cycle page, AMP and pyrophosphate as on the β-oxidation page): bicarbonate $\mathrm{HCO_3^{-}}$ ($c=-2$), ammonia $\mathrm{H_4N^{+}}$ ($c=-3$), carbamoyl phosphate $\mathrm{CH_2NO_5P^{2-}}$ ($c=-4$), ornithine $\mathrm{C_5H_{13}N_2O_2^{+}}$ ($c=-12$), citrulline $\mathrm{C_6H_{13}N_3O_3}$ ($c=-13$), aspartate $\mathrm{C_4H_6NO_4^{-}}$ ($c=-7$), argininosuccinate $\mathrm{C_{10}H_{17}N_4O_6^{-}}$ ($c=-18$), arginine $\mathrm{C_6H_{15}N_4O_2^{+}}$ ($c=-14$), urea $\mathrm{CH_4N_2O}$ ($c=-4$).

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.3.4.16, carbamoyl-phosphate synthase (ammonia), 2 ATP $+\ \mathrm{NH_3}+$ hydrogencarbonate $=$ 2 ADP $+$ phosphate $+$ carbamoyl phosphate (overall reaction; created 1965 as EC 2.7.2.5, transferred 1978); EC 6.3.4.5, argininosuccinate synthase, ATP $+$ L-citrulline $+$ L-aspartate $=$ AMP $+$ diphosphate $+$ 2-($N^\omega$-L-arginino)succinate (created 1961); EC 4.2.1.1, carbonic anhydrase, $\mathrm{H_2CO_3}=\mathrm{CO_2}+\mathrm{H_2O}$ (created 1961, modified 2016).
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "The urea cycle": the ornithine transcarbamoylase reaction, argininosuccinate formation driven by ATP, cleavage to arginine and fumarate, arginase, and the overall reaction.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.5 "Amino Acids and the Urea Cycle", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.05%3A_Amino_Acids_and_the_Urea_Cycle>, urea cycle subsection: carbamoyl phosphate from bicarbonate, ammonia and ATP; citrulline with aspartate and ATP to argininosuccinate; fumarate split off; ammonia converted to urea using bicarbonate and the amine from aspartate; the cycle takes in 3 ATP, produces 2 ADP and one AMP, and uses 4 ATP since AMP is equivalent to 2 ATP.
