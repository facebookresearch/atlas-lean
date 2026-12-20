# Net reaction of palmitate synthesis from acetyl-CoA

Building one palmitate from eight acetyl-CoA takes seven ATP and fourteen NADPH. Acetyl-CoA carboxylase makes seven malonyl-CoA at the price of seven ATP equivalents, and the fatty-acid synthase system then adds seven two-carbon units to one acetyl-CoA primer, using two NADPH for each, while seven carbon dioxide leave.

**Setting.** As for the [net reaction of glycolysis](../metabolism-and-bioenergetics/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, with NADP⁺ and NADPH distinct reactants. Bicarbonate and carbon dioxide are as on the [gluconeogenesis page](../metabolism-and-bioenergetics/net-reaction-of-gluconeogenesis-from-pyruvate.md): carbon dioxide is the molecule $\mathrm{CO_2}$(aq), bicarbonate the reactant whose species are carbonic acid, hydrogen carbonate and carbonate. Palmitate denotes the saturated sixteen-carbon fatty acid, whatever its state of protonation. The intermediates bound to the acyl carrier protein inside the synthase are not tracked; the synthase is one reaction, as the cited source prints it. Costs are in ATP equivalents as the sources count them ([ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)): each ATP converted to ADP costs one.

| Step | Enzyme | Reaction | Times |
| --- | --- | --- | --- |
| 1 | acetyl-CoA carboxylase | acetyl-CoA $+$ bicarbonate $+$ ATP $\to$ malonyl-CoA $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 7 |
| 2 | fatty-acid synthase system | acetyl-CoA $+\ 7$ malonyl-CoA $+\ 14$ NADPH $\to$ palmitate $+\ 8$ CoA $+\ 7$ carbon dioxide $+\ 14$ NADP⁺ $+\ 6\,\mathrm{H_2O}$ | 1 |
| 2′ | carbonic anhydrase, reversed | carbon dioxide $+\ \mathrm{H_2O}\to$ bicarbonate | 7 |

Step 1 and the form of step 2 with $n$ in place of 7 are printed by the cited source (the source prints no water, which is fixed by atom balance; see the Expansion).

**Statement.** The sum of the steps with these counts is

$$
8\,\text{acetyl-CoA}+7\,\mathrm{ATP}+14\,\mathrm{NADPH}+\mathrm{H_2O}\longrightarrow\text{palmitate}+8\,\mathrm{CoA}+7\,\mathrm{ADP}+7\,\mathrm P_{\mathrm i}+14\,\mathrm{NADP^+}.
$$

For $6\le n\le10$, the long-chain products of the synthase reaction (an unbranched saturated fatty acid with $2n+2$ carbons, from 14 to 22), the same steps with $n$ in place of 7 give

$$
(n+1)\,\text{acetyl-CoA}+n\,\mathrm{ATP}+2n\,\mathrm{NADPH}+\mathrm{H_2O}\longrightarrow\text{fatty acid}+(n+1)\,\mathrm{CoA}+n\,\mathrm{ADP}+n\,\mathrm P_{\mathrm i}+2n\,\mathrm{NADP^+}.
$$

1. The cost of palmitate is seven ATP equivalents, all at step 1, and fourteen NADPH, all at step 2. Within $6\le n\le10$, each further two carbons cost one ATP equivalent and two NADPH.
2. No net bicarbonate or carbon dioxide appears: the seven bicarbonate taken up at step 1 match the seven carbon dioxide released at step 2, which step 2′ rehydrates to bicarbonate.
3. If all fourteen NADPH came from the [oxidative phase of the pentose phosphate pathway](../metabolism-and-bioenergetics/oxidative-phase-of-the-pentose-phosphate-pathway.md), at two NADPH per glucose 6-phosphate, the synthesis would use seven glucose 6-phosphate. Other NADPH sources would lower that number.

## Context

Lipid biochemistry. The page records the overall stoichiometry of de novo synthesis of palmitate in the cytosol: carboxylation of acetyl-CoA to malonyl-CoA, followed by repeated condensation, reduction, dehydration and reduction on the synthase until the chain reaches sixteen carbons. The overall equation and consequences 1–3 are computed from the listed steps. Longer or unsaturated fatty acids and the regulation of acetyl-CoA carboxylase are outside the page.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)
- [Oxidative phase of the pentose phosphate pathway](../metabolism-and-bioenergetics/oxidative-phase-of-the-pentose-phosphate-pathway.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)
- [Oxidative phase of the pentose phosphate pathway](../metabolism-and-bioenergetics/oxidative-phase-of-the-pentose-phosphate-pathway.md)

## Remarks

The source's claims beyond the statement above.

- *Primer and malonyl-CoA carbon origin.* Ahern, Rajagopal and Tan (Section 6.3, subsections Cytoplasmic reactions and Dehydration) describe cytosolic fatty acid synthesis as beginning with one acetyl-ACP condensed with malonyl-ACP and adding two-carbon units from malonyl-ACP in successive cycles until 16-carbon palmitoyl-ACP is cleaved to palmitic acid. Abali et al. (Chapter 16, Section III.C and Section III.D) note that 14 NADPH are consumed per palmitate synthesized and that every carbon except the two methyl-end carbons from the initial acetyl-CoA enters via malonyl-CoA.

## Expansion

*Source status.* The enzyme list prints step 1 and the synthase reaction, acetyl-CoA $+\ n$ malonyl-CoA $+\ 2n$ NADPH $+\ 2n\,\mathrm H^+=$ a long-chain fatty acid $+\ (n+1)$ CoA $+\ n\,\mathrm{CO_2}+2n$ NADP⁺, and calls a long-chain fatty acid one with 13 to 22 carbons. It prints no water. With hydrogen ions left out, the water coefficient must be read off an atom balance, and the page does this rather than quoting it: the oxygen of the seven carboxylations and the sixteen-carbon product fix it at $n-1=6$ for palmitate. The list states only a long-chain fatty acid. A saturated unbranched acid made from one acetyl-CoA and $n$ malonyl-CoA has $2n+2$ carbons, so the even chain lengths 14 to 22 of the glossary entry correspond to $6\le n\le10$, and the page states the general formula only in that range. The page takes $n=7$, palmitate, as the case studied, matching the cytosolic product described by Ahern, Rajagopal and Tan and by Abali et al. As a sum of step vectors the formula also balances for smaller $n$ (see the consistency check), but the page does not claim that the synthase makes those products.

*Vector sum.* Adding the step vectors over named reactants, seven times step 1, once step 2 and seven times step 2′: bicarbonate cancels between steps 1 and 2′, malonyl-CoA between steps 1 and 2, and carbon dioxide between steps 2 and 2′. Water is released six times at step 2 and taken up seven times at step 2′, a net uptake of one. Acetyl-CoA enters seven times at step 1 and once at step 2; coenzyme A leaves eight times at step 2; ATP, ADP and phosphate occur seven times each at step 1; NADPH and NADP⁺ occur fourteen times each at step 2. The sum fixes every coefficient. For consequence 1 the seven carboxylations convert ATP to ADP at one each and the synthase converts no ATP.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species of the glycolysis, gluconeogenesis, pentose phosphate pathway and citric-acid-cycle pages (ATP, ADP, phosphate, water, NADPH, NADP⁺, CoA, acetyl-CoA, carbon dioxide, bicarbonate) and these: malonyl-CoA $\mathrm{C_{24}H_{33}N_7O_{19}P_3S^{5-}}$ ($c=-38$) and the fatty acid $\mathrm{C}_m\mathrm{H}_{2m}\mathrm{O_2}$ ($c=-2m$, as on the β-oxidation page). The check was run for $n=1,\dots,10$ for step 1, step 2 with $n-1$ water and the sum; the net is the sum of the steps for each $n$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.4.1.2, acetyl-CoA carboxylase, ATP $+$ acetyl-CoA $+$ hydrogencarbonate $=$ ADP $+$ phosphate $+$ malonyl-CoA (created 1961, modified 2018); EC 2.3.1.85, fatty-acid synthase system, acetyl-CoA $+\ n$ malonyl-CoA $+\ 2n$ NADPH $+\ 2n\,\mathrm H^+=$ a long-chain fatty acid $+\ (n+1)$ CoA $+\ n\,\mathrm{CO_2}+2n$ NADP⁺, with the glossary entry for a long-chain fatty acid (created 1984, modified 2019); EC 4.2.1.1, carbonic anhydrase, $\mathrm{H_2CO_3}=\mathrm{CO_2}+\mathrm{H_2O}$ (created 1961, modified 2016).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.3 "Fats and Fatty Acids", subsections on Fatty acid synthase, Cytoplasmic reactions and Dehydration, <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.03%3A_Fats_and_Fatty_Acids>: cytosolic synthesis of 16-carbon palmitic acid starting from acetyl-ACP and malonyl-ACP with repeated two-carbon additions from malonyl-ACP and NADPH-dependent reductions.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section III, subsections III.C and III.D: 14 NADPH required per palmitate, malonyl-CoA origin of all carbons except the two methyl-end carbons from the initial acetyl-CoA, and chain termination at 16 carbons.
