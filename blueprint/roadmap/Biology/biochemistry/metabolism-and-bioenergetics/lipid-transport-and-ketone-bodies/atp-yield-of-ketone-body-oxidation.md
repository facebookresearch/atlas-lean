# ATP yield of ketone body oxidation

Outside the liver, acetoacetate is activated to acetoacetyl-CoA by taking the CoA of succinyl-CoA and is then split into two acetyl-CoA. Taking the CoA from succinyl-CoA skips the GTP that succinyl-CoA synthetase would have made, so activation costs one ATP equivalent. Under the P/O values $2.5$ and $1.5$, complete oxidation yields $19$ ATP per acetoacetate and $21.5$ per (R)-3-hydroxybutyrate, or $20$ and $22.5$ when the activation cost is left out.

**Setting.** As for the [β-oxidation page](../beta-oxidation-of-an-even-chain-saturated-fatty-acid.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged, oxidation mitochondrial throughout. NAD⁺ and NADH are distinct reactants. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../atp-equivalent-count-of-a-reaction.md)), with GTP counted as ATP. Each listed step is printed by the cited sources.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | 3-hydroxybutyrate dehydrogenase (EC 1.1.1.30) | (R)-3-hydroxybutyrate $+\ \mathrm{NAD^+}\to$ acetoacetate $+$ NADH |
| 2 | 3-oxoacid CoA-transferase (EC 2.8.3.5) | acetoacetate $+$ succinyl-CoA $\to$ acetoacetyl-CoA $+$ succinate |
| 3 | acetyl-CoA C-acetyltransferase, thiolase (EC 2.3.1.9) | acetoacetyl-CoA $+$ CoA $\to 2$ acetyl-CoA |
| S | succinyl-CoA synthetase (GDP-forming), the cycle step that step 2 bypasses | succinyl-CoA $+$ GDP $+\ \mathrm P_{\mathrm i}\to$ succinate $+$ GTP $+$ CoA |

Step 1 is used only when the fuel is (R)-3-hydroxybutyrate.

**Statement.**

1. Step 2 minus step S is

    $$
    \text{acetoacetate}+\mathrm{CoA}+\mathrm{GTP}\longrightarrow\text{acetoacetyl-CoA}+\mathrm{GDP}+\mathrm P_{\mathrm i},
    $$

    so activation through the transferase costs one ATP equivalent compared with the succinyl-CoA going through step S. Adding step 3 gives

    $$
    \text{acetoacetate}+2\,\mathrm{CoA}+\mathrm{GTP}\longrightarrow2\,\text{acetyl-CoA}+\mathrm{GDP}+\mathrm P_{\mathrm i}.
    $$

2. *Yield.* Oxidizing each acetyl-CoA through the [citric acid cycle](../net-reaction-of-the-citric-acid-cycle.md) (3 NADH, 1 FADH₂ and 1 GTP per turn) and reoxidizing all carriers with [P/O ratios](../p-o-ratio.md) $p_{\mathrm N}$ for NADH and $p_{\mathrm F}$ for FADH₂ yields

    $$
    Y_{\mathrm{AcAc}}=2\,(3p_{\mathrm N}+p_{\mathrm F}+1)-1,\qquad Y_{\mathrm{3HB}}=Y_{\mathrm{AcAc}}+p_{\mathrm N}
    $$

    ATP, which are $19$ and $21.5$ for $p_{\mathrm N}=2.5$, $p_{\mathrm F}=1.5$.
3. Leaving the activation cost out gives $2\,(3p_{\mathrm N}+p_{\mathrm F}+1)$ and that plus $p_{\mathrm N}$, which are $20$ and $22.5$.

The page does not cover the making of ketone bodies in the liver, how fast tissues take them up, or acetone.

## Context

Fuel metabolism. The liver makes ketone bodies but lacks the transferase of step 2, so it releases them to other tissues such as heart, skeletal muscle and brain, which oxidize them by steps 2 and 3. The first source states the yields $20$ and $22.5$ ATP for acetoacetate and β-hydroxybutyrate, which is item 3. The one-ATP cost of item 1 and the totals of item 2 are computed here from the listed steps; they are not quoted from the sources. The [ketone body ratio page](ketone-body-ratio-set-by-the-nad-ratio.md) covers the equilibrium of step 1.

## Depends on

- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../p-o-ratio.md)
- [ATP-equivalent bookkeeping](../atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../p-o-ratio.md)

## Expansion

*Source status.* The three ketolysis steps are printed by the IUBMB enzyme list and by the figure legend of the second source; step S is the cycle step on the citric acid cycle page. The first source gives $20$ and $22.5$ ATP. The sums below are computed here.

*Item 1.* Subtracting step S from step 2 cancels succinyl-CoA and succinate and leaves acetoacetate $+$ CoA $+$ GTP $\to$ acetoacetyl-CoA $+$ GDP $+\ \mathrm P_{\mathrm i}$; adding step 3 replaces acetoacetyl-CoA $+$ CoA by two acetyl-CoA.

*Item 2.* Two acetyl-CoA give $6$ NADH, $2$ FADH₂ and $2$ GTP, worth $6p_{\mathrm N}+2p_{\mathrm F}+2=15+3+2=20$; subtracting the GTP of item 1 gives $19$. Step 1 adds one NADH, $p_{\mathrm N}=2.5$, so $21.5$. Item 3 is the same count without the subtraction.

## Sources

- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section on liver fuel use: the liver lacks succinyl-CoA transferase, so it releases ketones for other tissues such as the heart, skeletal muscle and the brain, where they are oxidized in a process known as ketolysis to generate 20 and 22.5 ATP (acetoacetate and β-hydroxybutyrate, respectively).
- A. B. Kahraman, Y. Yıldız, A. Dursun, S. Sivri, T. Coşkun and A. Tokatlı, *Comparison of ketogenesis and ketolysis defects: a retrospective single-center study of 30 patients*, Turkish Archives of Pediatrics 60(5) (2025) 491–499, <https://doi.org/10.5152/turkarchpediatr.2025.25156>, Figure 1 legend: for peripheral use (ketolysis), acetoacetate is activated to acetoacetyl-CoA by succinyl-CoA:3-oxoacid CoA transferase and then cleaved into 2 acetyl-CoA by mitochondrial acetoacetyl-CoA thiolase.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 1.1.1.30, 3-hydroxybutyrate dehydrogenase, (R)-3-hydroxybutanoate $+\ \mathrm{NAD^+}=$ acetoacetate $+$ NADH $+\ \mathrm H^+$, <https://iubmb.qmul.ac.uk/enzyme/EC1/1/1/30.html>; EC 2.8.3.5, 3-oxoacid CoA-transferase, succinyl-CoA $+$ a 3-oxo acid $=$ succinate $+$ a 3-oxoacyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC2/8/3/5.html>; EC 2.3.1.9, acetyl-CoA C-acetyltransferase, 2 acetyl-CoA $=$ CoA $+$ acetoacetyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/9.html>.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section V.B, "Ketolysis".
