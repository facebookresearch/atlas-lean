# β-oxidation of an odd-chain saturated fatty acid

An unbranched saturated fatty acid with an odd number $m\ge5$ of carbons is activated at a cost of two ATP equivalents and broken down by $(m-3)/2$ rounds of β-oxidation into $(m-3)/2$ acetyl-CoA and one propionyl-CoA. Propionyl-CoA is carboxylated, at a cost of one ATP, and rearranged to succinyl-CoA, so reaching succinyl-CoA costs three ATP equivalents in all.

**Setting.** As for the [β-oxidation of an even-chain fatty acid](../metabolism-and-bioenergetics/beta-oxidation-of-an-even-chain-saturated-fatty-acid.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged, oxidation mitochondrial throughout, with the activation step A and the four steps of one β-oxidation round as listed on that page. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)). Bicarbonate is written $\mathrm{HCO_3^-}$. $\mathrm C_m$ denotes the fatty acid. The three steps from propionyl-CoA are printed by the cited sources.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| P1 | propionyl-CoA carboxylase (EC 6.4.1.3) | propionyl-CoA $+$ ATP $+\ \mathrm{HCO_3^-}\to$ (S)-methylmalonyl-CoA $+$ ADP $+\ \mathrm P_{\mathrm i}$ |
| P2 | methylmalonyl-CoA epimerase (EC 5.1.99.1) | (S)-methylmalonyl-CoA $\to$ (R)-methylmalonyl-CoA |
| P3 | methylmalonyl-CoA mutase (EC 5.4.99.2), with adenosylcobalamin | (R)-methylmalonyl-CoA $\to$ succinyl-CoA |

**Statement.** Let $k=(m-3)/2$.

1. Activation and $k$ rounds of β-oxidation, run for chain lengths $\ell=m,m-2,\dots,5$, sum to

    $$
    \mathrm C_m+(k+1)\,\mathrm{CoA}+\mathrm{ATP}+k\,(\mathrm{FAD}+\mathrm{NAD^+}+\mathrm{H_2O})\longrightarrow k\,\text{acetyl-CoA}+\text{propionyl-CoA}+\mathrm{AMP}+\mathrm{PP_i}+k\,(\mathrm{FADH_2}+\mathrm{NADH}).
    $$

2. Steps P1–P3 sum to propionyl-CoA $+$ ATP $+\ \mathrm{HCO_3^-}\to$ succinyl-CoA $+$ ADP $+\ \mathrm P_{\mathrm i}$, a cost of one ATP equivalent; with item 1 the cost of reaching succinyl-CoA is three ATP equivalents.
3. *Yield of the acetyl part.* Oxidizing the $k$ acetyl-CoA through the [citric acid cycle](../metabolism-and-bioenergetics/net-reaction-of-the-citric-acid-cycle.md) and reoxidizing all carriers with [P/O ratios](../metabolism-and-bioenergetics/p-o-ratio.md) $p_{\mathrm N}$ and $p_{\mathrm F}$, with GTP counted as ATP, and subtracting the three ATP equivalents of item 2, gives

    $$
    k\,(p_{\mathrm N}+p_{\mathrm F})+k\,(3p_{\mathrm N}+p_{\mathrm F}+1)-3
    $$

    ATP, which is $14k-3$ for $p_{\mathrm N}=2.5$, $p_{\mathrm F}=1.5$.
4. Heptadecanoic acid, $m=17$: $k=7$ rounds, 7 acetyl-CoA, 1 propionyl-CoA, 7 FADH₂ and 7 NADH, and item 3 gives $95$.

Item 3 does not count the succinyl-CoA: the page stops there and says nothing about how its carbons are used. Unsaturated and branched fatty acids are outside the statement.

## Context

Fatty acid oxidation. Most fatty acids of biological origin have an even number of carbons. The sources state that oxidation of an odd-chain fatty acid ends with the three-carbon propionyl-CoA, which β-oxidation cannot break down further, and that propionyl-CoA is carboxylated to D-methylmalonyl-CoA, changed to L-methylmalonyl-CoA and rearranged to succinyl-CoA by a vitamin B12-dependent mutase; D and L here are the (S) and (R) forms named by the enzyme list. Propionyl-CoA also comes from the breakdown of valine, isoleucine, methionine and threonine. The net reactions and counts are computed here from the listed steps; they are not quoted from the sources.

## Depends on

- [β-oxidation of an even-chain saturated fatty acid](../metabolism-and-bioenergetics/beta-oxidation-of-an-even-chain-saturated-fatty-acid.md)
- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../metabolism-and-bioenergetics/net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../metabolism-and-bioenergetics/p-o-ratio.md)
- [ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [β-oxidation of an even-chain saturated fatty acid](../metabolism-and-bioenergetics/beta-oxidation-of-an-even-chain-saturated-fatty-acid.md)
- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../metabolism-and-bioenergetics/net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../metabolism-and-bioenergetics/p-o-ratio.md)

## Expansion

*Item 1.* Each round shortens the acyl chain by two carbons and releases one acetyl-CoA, with one FADH₂ and one NADH. Starting from $\mathrm C_m$-CoA, $k$ rounds leave $\mathrm C_{m-2k}$-CoA $=\mathrm C_3$-CoA, which is propionyl-CoA. CoA enters once at activation and once per round, $k+1$ in all, and leaves bound in $k$ acetyl-CoA and one propionyl-CoA.

*Item 2.* In P1–P3 the two methylmalonyl-CoA forms cancel; the only nucleotide used is one ATP made into ADP, counted as one. Activation counts two because ATP becomes AMP.

*Item 3.* $k$ rounds give $k$ NADH and $k$ FADH₂, worth $k(p_{\mathrm N}+p_{\mathrm F})=4k$; $k$ turns of the cycle give $3k$ NADH, $k$ FADH₂ and $k$ GTP, worth $k(3\cdot2.5+1.5+1)=10k$; minus $3$. Item 4: $14\cdot7-3=95$.

## Sources

- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.3 "Fats and Fatty Acids", subsection "Oxidation of odd chain fatty acids", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.03%3A_Fats_and_Fatty_Acids>: oxidation of fatty acids with odd numbers of carbons ultimately produces propionyl-CoA, which cannot be oxidized further in β-oxidation; it is carboxylated to D-methylmalonyl-CoA, isomerized to L-methylmalonyl-CoA and rearranged to succinyl-CoA by methylmalonyl-CoA mutase, which uses the B12 coenzyme.
- M. R. Baumgartner et al., *Proposed guidelines for the diagnosis and management of methylmalonic and propionic acidemia*, Orphanet Journal of Rare Diseases 9 (2014) 130, <https://doi.org/10.1186/s13023-014-0130-8>, Background: propionyl-CoA carboxylase (EC 6.4.1.3) carries out the biotin-dependent conversion of propionyl-CoA to D-methylmalonyl-CoA, which is racemised to L-methylmalonyl-CoA and isomerised to succinyl-CoA by methylmalonyl-CoA mutase (EC 5.4.99.2) with adenosylcobalamin; these steps carry metabolites from valine, isoleucine, methionine, threonine, odd-chain fatty acids and the cholesterol side chain into the tricarboxylic acid cycle.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 6.4.1.3, propionyl-CoA carboxylase, ATP $+$ propanoyl-CoA $+\ \mathrm{HCO_3^-}=$ ADP $+$ phosphate $+$ (S)-methylmalonyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC6/4/1/3.html>; EC 5.1.99.1, methylmalonyl-CoA epimerase, (R)-methylmalonyl-CoA $=$ (S)-methylmalonyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC5/1/99/1.html>; EC 5.4.99.2, methylmalonyl-CoA mutase, (R)-methylmalonyl-CoA $=$ succinyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC5/4/99/2.html>.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section IV.B, "Fatty acid β-oxidation".
