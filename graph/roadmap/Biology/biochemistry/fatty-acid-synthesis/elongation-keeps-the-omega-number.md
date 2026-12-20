# Elongation at the carboxyl end keeps the omega number

Lengthening a fatty acid by two-carbon units at its carboxyl end does not change the omega number, because every double bond moves two carbons farther from the carboxyl carbon while the chain grows by the same two. An omega-6 acid stays omega-6 through any number of elongation rounds.

**Setting.** Fatty acids are $m{:}d(x_1,\dots,x_d)$ as in the [omega number of a fatty acid](omega-number-of-a-fatty-acid.md), with $d\ge1$. *Elongation* of such an acid is the acid obtained by adding two carbons at the carboxyl end. The old carbon C-$j$ becomes C-$(j+2)$, the two new carbons are C-1 and C-2, and the double bonds already present are unchanged. This is the carbon bookkeeping of the condensation step, which the elongase carries out on coenzyme A thioesters (EC 2.3.1.199) and the fatty-acid synthase system on acyl-carrier-protein thioesters (EC 2.3.1.41, one of the activities of EC 2.3.1.85). In both cases the acyl group and the malonyl group give a 3-oxoacyl thioester and carbon dioxide, so that the former carbonyl carbon of the acyl group becomes C-3. The 3-oxo group is then reduced, dehydrated and reduced by the further enzymes of the cycle; the page assumes that these steps leave the old double bonds in place.

**Statement.** If $a'$ is the elongation of $a=m{:}d(x_1,\dots,x_d)$, then $a'=(m+2){:}d(x_1+2,\dots,x_d+2)$ and

1. for each $i$ the $(n-x)$ position of the $i$-th double bond is the same in $a$ and $a'$, namely $m-x_i=(m+2)-(x_i+2)$;
2. $\omega(a')=\omega(a)$, and for $k$ rounds of elongation $\omega$ is still $\omega(a)$ and the acid is $(m+2k){:}d(x_1+2k,\dots,x_d+2k)$.

For example, elongation of γ-linolenic acid 18:3(6,9,12), omega-6, gives 20:3(8,11,14), omega-6, since $20-14=6$.

## Context

Lipid biochemistry. The page records why an acid's omega family is preserved when its chain is elongated: all new carbons enter at the carboxyl end, away from the methyl end that the omega number counts from. It does not say which elongation or desaturation steps occur in any organism, which acids are made in humans, or which are essential.

## Depends on

- [Omega number of a fatty acid](omega-number-of-a-fatty-acid.md)

## Proof depends on

- [Omega number of a fatty acid](omega-number-of-a-fatty-acid.md)

## Expansion

*Proof.* The new acid has $m+2$ carbons and the carbon formerly numbered $x_i$, with its double bond to the next carbon, is now numbered $x_i+2$. The $(n-x)$ position is $(m+2)-(x_i+2)=m-x_i$, which is item 1. The omega number is the position for the largest $x_i$, so $\omega(a')=m+2-(x_d+2)=\omega(a)$. Item 2 for $k$ rounds follows by induction.

*Source status.* EC 2.3.1.199 prints the condensation reaction on very-long-chain substrates, a very-long-chain acyl-CoA $+$ malonyl-CoA $=$ a very-long-chain 3-oxoacyl-CoA $+\ \mathrm{CO_2}+$ CoA, with its glossary defining a very-long-chain acyl-CoA as an acyl-CoA thioester whose acyl chain has 23 or more carbons; its comment also describes this enzyme as the initial elongase subunit that extends palmitoyl-CoA (C16) and stearoyl-CoA (C18), and cross-references a very-long-chain 3-oxoacyl-CoA reductase, a 3-hydroxyacyl dehydratase and an enoyl-CoA reductase. EC 2.3.1.85 lists the matching four activities on acyl-carrier-protein intermediates, and EC 2.3.1.41 prints an acyl-[acyl-carrier protein] $+$ malonyl-[acyl-carrier protein] $=$ a 3-oxoacyl-[acyl-carrier protein] $+\ \mathrm{CO_2}+$ [acyl-carrier protein] with glossary formulas R-CO-[acyl-carrier protein], HOOC-CH$_2$-CO-[acyl-carrier protein] and R-CO-CH$_2$-CO-[acyl-carrier protein], placing the former acyl carbonyl carbon at C-3 of the product. Preservation of pre-existing double bonds through the full cycle is a modelling assumption stated in the setting.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.3.1.199, very-long-chain 3-oxoacyl-CoA synthase, a very-long-chain acyl-CoA $+$ malonyl-CoA $=$ a very-long-chain 3-oxoacyl-CoA $+\ \mathrm{CO_2}+$ CoA (created 2012), with its glossary entry (acyl chain of 23 or more carbons), comment noting its role as the initial elongase subunit acting on palmitoyl-CoA and stearoyl-CoA, and cross-references to EC 1.1.1.330, EC 4.2.1.134 and EC 1.3.1.93; EC 2.3.1.85, fatty-acid synthase system (created 1984, modified 2019), listing EC 2.3.1.38, EC 2.3.1.39 and EC 2.3.1.41; EC 2.3.1.41, β-ketoacyl-acyl-carrier-protein synthase I, an acyl-[acyl-carrier protein] $+$ malonyl-[acyl-carrier protein] $=$ a 3-oxoacyl-[acyl-carrier protein] $+\ \mathrm{CO_2}+$ [acyl-carrier protein], with glossary entries for the three ACP thioesters (created 1972, modified 2006).
- IUPAC–IUB Commission on Biochemical Nomenclature (CBN), *Nomenclature of Lipids, Recommendations 1976*, <https://iupac.qmul.ac.uk/lipid/>, rule Lip-1.16 and Appendix A, for the $(n-x)$ position and the locants of γ-linolenic acid 18:3(6,9,12).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.3 "Fats and Fatty Acids", subsections on Cytoplasmic reactions and Dehydration, <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.03%3A_Fats_and_Fatty_Acids>: condensation of acetyl-ACP with malonyl-ACP followed by repeated two-carbon additions from malonyl-ACP up to 16-carbon palmitoyl-ACP.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section III.C: carbon origin in palmitate synthesis (only the two methyl-end carbons come directly from the initial acetyl-CoA, while the rest pass through malonyl-CoA).
