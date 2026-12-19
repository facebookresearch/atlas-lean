# Net reaction of the polyol pathway

The polyol pathway turns glucose into fructose through sorbitol: aldose reductase reduces glucose to sorbitol with NADPH, and sorbitol dehydrogenase oxidizes sorbitol to fructose with NAD⁺. Sorbitol cancels in the sum, so the net reaction is glucose $+$ NADPH $+$ NAD⁺ $\to$ fructose $+$ NADP⁺ $+$ NADH, with no ATP.

**Setting.** As for the [net reaction of glycolysis](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): reactants are biochemical reactants at specified pH, written without hydrogen ions or charge. Sorbitol is D-glucitol. NAD⁺, NADH, NADP⁺ and NADPH name four distinct reactants; the superscript is part of the name. Each step is taken once. Step 1 is the case of glucose and NADPH of the reaction that the enzyme list prints for aldose reductase in general; step 2 is the reaction of sorbitol dehydrogenase on D-glucitol that the cited reviews print (see Context).

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | aldose reductase (EC 1.1.1.21) | glucose $+$ NADPH $\to$ sorbitol $+$ NADP⁺ |
| 2 | sorbitol dehydrogenase, listed as L-iditol 2-dehydrogenase (EC 1.1.1.14) | sorbitol $+$ NAD⁺ $\to$ fructose $+$ NADH |

**Statement.** The sum of the two steps is

$$
\text{glucose}+\mathrm{NADPH}+\mathrm{NAD^+}\longrightarrow\text{fructose}+\mathrm{NADP^+}+\mathrm{NADH}.
$$

1. Sorbitol is formed at step 1 and used at step 2, so it does not appear in the net reaction.
2. Glucose and fructose both have the formula $\mathrm{C_6H_{12}O_6}$, so the net reaction changes one hexose into another. One reduced carrier, NADPH, is replaced by one other reduced carrier, NADH, and one NAD⁺ is used while one NADP⁺ is formed.
3. No ATP, ADP, phosphate or other phosphate-containing reactant appears in the net reaction.

## Context

Glucose metabolism by a route separate from glycolysis. The enzyme list prints aldose reductase as alditol $+$ NAD(P)⁺ $=$ aldose $+$ NAD(P)H $+$ H⁺ with a wide substrate specificity, and a review states that the enzyme reduces glucose to sorbitol at the expense of NADPH. The enzyme list prints L-iditol 2-dehydrogenase as L-iditol $+$ NAD⁺ $=$ L-sorbose $+$ NADH $+$ H⁺, says it acts on several sugar alcohols including D-glucitol, and says it is specific to NAD⁺. It does not print fructose as the product from D-glucitol; that step rests on the two reviews, which state that sorbitol dehydrogenase converts sorbitol to fructose; the first adds that it makes NADH from NAD⁺. The page gives no flux, no tissue, no equilibrium constants and says nothing about diabetes or its complications. The net reaction and items 1–3 are computed here from the printed steps; they are not quoted from the sources.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* The two steps and the order of the pathway are printed by the reviews. The enzyme list gives the general form of step 1 and a different printed reaction for step 2, as described in Context. The net equation is the ordinary sum of the two steps, computed here.

*Vector sum.* Write each step as a vector over the named reactants, positive on products. Adding step 1 and step 2 once each cancels sorbitol (one formed, one used); glucose, NADPH and NAD⁺ remain on the left and fructose, NADP⁺ and NADH on the right, each with coefficient 1.

*Consistency check.* Each step, and so the net, is balanced in C, H, N, O, P and S and satisfies $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species (glucose $\mathrm{C_6H_{12}O_6}$ ($c=-12$), NAD⁺ ($c=-27$) and NADH ($c=-29$) as on the glycolysis page, NADP⁺ ($c=-28$) and NADPH ($c=-30$) as on the pentose-phosphate page) and these two, written here from their structures: fructose $\mathrm{C_6H_{12}O_6}$ ($c=-12$) and sorbitol $\mathrm{C_6H_{14}O_6}$ ($c=-14$). For step 1, $-12-30=-42=-14-28$; for step 2, $-14-27=-41=-12-29$; for the net, $-12-30-27=-69=-12-28-29$. Element balance alone cannot check the carrier counts, since each oxidized and reduced pair has the same atoms other than hydrogen.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 1.1.1.21, aldose reductase, alditol $+$ NAD(P)⁺ $=$ aldose $+$ NAD(P)H $+$ H⁺, wide specificity (created 1961, modified 2019); EC 1.1.1.14, L-iditol 2-dehydrogenase, L-iditol $+$ NAD⁺ $=$ L-sorbose $+$ NADH $+$ H⁺, with the comment that it acts on D-glucitol among other sugar alcohols and is specific to NAD⁺ (created 1961, modified 2011).
- L.-J. Yan, "Redox imbalance stress in diabetes mellitus: Role of the polyol pathway", *Animal Model and Experimental Medicine* 1(1) (2018), 7–13, <https://doi.org/10.1002/ame2.12001>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5975374/>, abstract and section 2, "The polyol pathway": two reactions; aldose reductase reduces glucose to sorbitol with NADPH, and sorbitol dehydrogenase converts sorbitol to fructose with NAD⁺, making NADH.
- M. Singh, A. Kapoor and A. Bhatnagar, "Physiological and Pathological Roles of Aldose Reductase", *Metabolites* 11(10) (2021), 655, <https://doi.org/10.3390/metabo11100655>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8541668/>, section 1, "Introduction": aldose reductase converts glucose to sorbitol using NADPH as a cofactor, and the sorbitol is converted to fructose by sorbitol dehydrogenase.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 12, "Monosaccharide and Disaccharide Metabolism", Section II.F, "Glucose conversion to fructose via sorbitol".
