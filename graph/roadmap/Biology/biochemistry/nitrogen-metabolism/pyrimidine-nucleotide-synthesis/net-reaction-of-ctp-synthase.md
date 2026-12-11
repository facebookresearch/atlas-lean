# Net reaction of CTP synthase

CTP synthase turns UTP into CTP with ATP and glutamine. Its overall reaction is the sum of two partial reactions: hydrolysis of glutamine to glutamate and ammonia, and ATP-dependent amination of UTP by that ammonia. The ammonia cancels in the sum, one ATP becomes ADP and phosphate per CTP, and one water is consumed.

**Setting.** As for the [net reaction of glycolysis](../../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): reactants are biochemical reactants at specified pH, written without hydrogen ions or charge. Ammonia denotes the reactant whose species are ammonia and ammonium, as on the [urea-cycle page](../net-reaction-of-the-urea-cycle.md). The two partial reactions are those printed under EC 6.3.4.2, taken once each.

| Step | Reaction | Times |
| --- | --- | --- |
| 1a | glutamine $+\ \mathrm{H_2O}\to$ glutamate $+$ ammonia | 1 |
| 1b | $\mathrm{ATP}+\mathrm{UTP}+$ ammonia $\to\mathrm{ADP}+\mathrm P_{\mathrm i}+\mathrm{CTP}$ | 1 |

**Statement.** The sum of the steps is

$$
\mathrm{ATP}+\mathrm{UTP}+\text{glutamine}+\mathrm{H_2O}\longrightarrow\mathrm{ADP}+\mathrm P_{\mathrm i}+\mathrm{CTP}+\text{glutamate}.
$$

1. No ammonia appears in the net reaction: the one formed at step 1a is the one used at step 1b.
2. The reaction converts one ATP to ADP per CTP formed, so it costs one ATP equivalent in the bookkeeping of the [ATP-equivalent count of a reaction](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md), and it takes up one water, all at step 1a.
3. Of the nitrogen atoms, CTP has one more than UTP, and glutamine has one more than glutamate.
4. Step 1b alone, with ammonia supplied from the surrounding solution, is the reaction $\mathrm{ATP}+\mathrm{UTP}+\text{ammonia}\to\mathrm{ADP}+\mathrm P_{\mathrm i}+\mathrm{CTP}$ of the enzyme, with no glutamine.

## Context

Undergraduate biochemistry. The page records the overall stoichiometry of the last step of de novo CTP synthesis, the amination of UTP. The enzyme list prints the overall reaction of EC 6.3.4.2 without water, together with the two partial reactions, and notes that the enzyme can also use ammonia from the surrounding solution. The water of step 1a is needed for balance and is included here. The enzyme list also gives the enzyme an allosteric GTP-binding site, and a review says GTP enhances its activity; GTP is not a reactant of the net reaction and does not appear in it. The page does not describe regulation by CTP or GTP, the filament forms of the enzyme, or the source of UTP. The net reaction and items 1–4 are computed here from the printed steps; they are not quoted from the sources.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Expansion

*Source status.* The enzyme list prints the overall reaction $\mathrm{ATP}+\mathrm{UTP}+\text{L-glutamine}=\mathrm{ADP}+\text{phosphate}+\mathrm{CTP}+\text{L-glutamate}$ with the two partial reactions (1a) $\text{L-glutamine}+\mathrm{H_2O}=\text{L-glutamate}+\mathrm{NH_3}$ and (1b) $\mathrm{ATP}+\mathrm{UTP}+\mathrm{NH_3}=\mathrm{ADP}+\text{phosphate}+\mathrm{CTP}$. Taken literally, the printed overall reaction is not balanced in oxygen and hydrogen; the sum of (1a) and (1b), with the ammonia cancelled, is the printed overall reaction with the water of (1a) added on the left.

*Vector sum.* Write each step as a vector over the named reactants, positive on products. Adding step 1a and step 1b once each cancels ammonia (one formed, one used). Glutamine, water, ATP and UTP remain on the left, and glutamate, ADP, phosphate and CTP on the right, each with coefficient 1. For item 2, only step 1b has ATP and ADP as reactants, with one each.

*Consistency check.* Each step, and so the net, is balanced in C, N, O, P and S and satisfies $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species ATP $\mathrm{C_{10}H_{12}N_5O_{13}P_3^{4-}}$ ($c=-16$), ADP $\mathrm{C_{10}H_{12}N_5O_{10}P_2^{3-}}$ ($c=-15$), phosphate $\mathrm{HO_4P^{2-}}$ ($c=-3$) and water ($c=-2$) of the glycolysis page, ammonia $\mathrm{H_4N^{+}}$ ($c=-3$) of the urea-cycle page, and these: UTP $\mathrm{C_9H_{11}N_2O_{15}P_3^{4-}}$ ($c=-15$), CTP $\mathrm{C_9H_{12}N_3O_{14}P_3^{4-}}$ ($c=-16$), glutamine $\mathrm{C_5H_{10}N_2O_3}$ ($c=-10$) and glutamate $\mathrm{C_5H_8NO_4^{-}}$ ($c=-9$). For step 1a, $-10-2=-12=-9-3$; for step 1b, $-16-15-3=-34=-15-3-16$; for the net, $-16-15-10-2=-43=-15-3-16-9$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.3.4.2, CTP synthase (glutamine hydrolysing), ATP $+$ UTP $+$ L-glutamine $=$ ADP $+$ phosphate $+$ CTP $+$ L-glutamate (overall reaction), with the partial reactions (1a) L-glutamine $+\ \mathrm{H_2O}=$ L-glutamate $+\ \mathrm{NH_3}$ and (1b) ATP $+$ UTP $+\ \mathrm{NH_3}=$ ADP $+$ phosphate $+$ CTP; the comments on the allosteric GTP-binding site, the glutaminase site and the active site, and on the use of ammonia from the surrounding solution (created 1961, modified 2013).
- E. M. Lynch, Y. Lu, J. H. Park, L. Shao, J. M. Kollman and E. H. Rego, "Evolutionarily divergent *Mycobacterium tuberculosis* CTP synthase filaments are under selective pressure", *Nature Communications* 16 (2025), 5993, <https://doi.org/10.1038/s41467-025-60847-6> (CC BY-NC-ND 4.0), read in the Europe PMC full text of PMC12219555, "Introduction": the conversion of UTP to CTP is catalysed by CTP synthase; ammonia generated by glutamine hydrolysis in the glutaminase domain is transferred to the amidoligase domain and ligated to UTP in an ATP-dependent process, yielding CTP; GTP enhances the activity of the enzyme.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section VI.D, "CTP synthesis".
