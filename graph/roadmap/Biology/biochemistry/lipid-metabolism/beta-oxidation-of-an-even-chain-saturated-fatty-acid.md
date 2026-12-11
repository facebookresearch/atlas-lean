# β-oxidation of an even-chain saturated fatty acid

An unbranched saturated fatty acid with an even number $m\ge4$ of carbons is activated to its acyl-CoA at a cost of two ATP equivalents and then broken down by $m/2-1$ rounds of β-oxidation into $m/2$ acetyl-CoA, with one FADH₂ and one NADH per round. Under the P/O values $2.5$ and $1.5$, complete oxidation yields $7m-6$ ATP, $106$ for palmitate.

**Setting.** As for the [net reaction of glycolysis](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged, so the carnitine exchange that carries the acyl group into the matrix contributes no net reaction. NAD⁺ and NADH, and FAD and FADH₂, are distinct reactants. $\mathrm C_m$ denotes the fatty acid and $\mathrm C_m$-CoA its acyl-CoA; oxidation is mitochondrial throughout. Costs are in ATP equivalents as the sources count them ([ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)): ATP converted to AMP and pyrophosphate costs two. Each listed step is printed by the cited sources. Step A uses a chain-length-appropriate ligase: the medium-chain enzyme EC 6.2.1.2 acts on C4–C11 acids, including the $m=4$ endpoint, while EC 6.2.1.3 describes long-chain activation.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| A | acyl-CoA ligase appropriate to the chain length | $\mathrm C_m+$ CoA $+$ ATP $\to\mathrm C_m$-CoA $+$ AMP $+\ \mathrm{PP_i}$ | 1 |
| 1 | acyl-CoA dehydrogenase | $\mathrm C_\ell$-CoA $+$ FAD $\to$ trans-Δ²-enoyl-CoA $+\ \mathrm{FADH_2}$ | one per round |
| 2 | enoyl-CoA hydratase | enoyl-CoA $+\ \mathrm{H_2O}\to$ L-3-hydroxyacyl-CoA | one per round |
| 3 | 3-hydroxyacyl-CoA dehydrogenase | hydroxyacyl-CoA $+\ \mathrm{NAD^+}\to$ 3-ketoacyl-CoA $+$ NADH | one per round |
| 4 | thiolase | 3-ketoacyl-CoA $+$ CoA $\to\mathrm C_{\ell-2}$-CoA $+$ acetyl-CoA | one per round |

Rounds run for $\ell=m,m-2,\dots,4$; in the last round $\mathrm C_2$-CoA is acetyl-CoA.

**Statement.** With $k=m/2-1$ rounds, the sum is

$$
\mathrm C_m+\tfrac m2\,\mathrm{CoA}+\mathrm{ATP}+k\,(\mathrm{FAD}+\mathrm{NAD^+}+\mathrm{H_2O})\longrightarrow\tfrac m2\,\text{acetyl-CoA}+\mathrm{AMP}+\mathrm{PP_i}+k\,(\mathrm{FADH_2}+\mathrm{NADH}).
$$

1. Activation costs two ATP equivalents, whether or not the pyrophosphate is hydrolyzed.
2. *Yield.* Oxidizing each acetyl-CoA through the [citric acid cycle](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-the-citric-acid-cycle.md) and reoxidizing all carriers with [P/O ratios](../bioenergetics-and-carbohydrate-metabolism/p-o-ratio.md) $p_{\mathrm N}$ for NADH and $p_{\mathrm F}$ for FADH₂, with GTP counted as ATP, yields

    $$
    Y(m)=k\,(p_{\mathrm N}+p_{\mathrm F})+\tfrac m2\,(3p_{\mathrm N}+p_{\mathrm F}+1)-2
    $$

    ATP, which is $7m-6$ for $p_{\mathrm N}=2.5$, $p_{\mathrm F}=1.5$.
3. Palmitate, $m=16$: 7 rounds, 8 acetyl-CoA, 7 FADH₂ and 7 NADH, and $Y=106$. Leaving the activation cost out of the count gives $108$.

Odd-chain, unsaturated and branched fatty acids and peroxisomal oxidation need other steps and are outside the statement.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../bioenergetics-and-carbohydrate-metabolism/p-o-ratio.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](../bioenergetics-and-carbohydrate-metabolism/p-o-ratio.md)

## Expansion

*Source status.* The steps are printed by the sources. Judge and Dodd give $(m-2)/2$ NADH and FADH₂ from β-oxidation and the yield without activation, $10\cdot\tfrac m2+4\cdot\tfrac{m-2}2$, which is $108$ for palmitate; Fu and coauthors state $106$ for palmitate. The net equation for general $m$ and the subtraction of the activation cost are ordinary sums of the listed steps, computed here.

*Vector sum.* Each round shortens the acyl chain by two carbons and releases one acetyl-CoA, so $k$ rounds take $\mathrm C_m$-CoA to $\mathrm C_2$-CoA, which is acetyl-CoA, giving $k+1=m/2$ acetyl-CoA; CoA enters once at activation and once per round, $m/2$ in all. Part 2 adds $k$ NADH and $k$ FADH₂ to 3 NADH, 1 FADH₂ and 1 GTP per acetyl-CoA and subtracts the activation cost: $4k+10\cdot\tfrac m2-2=7m-6$.

*Consistency check.* With the Mg-free reference species $\mathrm C_m$ $\mathrm{C}_m\mathrm{H}_{2m}\mathrm{O_2}$ ($c=-2m$), $\mathrm C_\ell$-CoA $\mathrm{C}_{21+\ell}\mathrm{H}_{30+2\ell}\mathrm{N_7O_{17}P_3S^{4-}}$ ($c=-34-2\ell$), the enoyl-CoA with two hydrogens fewer, the hydroxyacyl-CoA with one oxygen more, the ketoacyl-CoA with one oxygen more and two hydrogens fewer, and the other species as on the glycolysis, gluconeogenesis and citric-acid-cycle pages plus AMP $\mathrm{C_{10}H_{12}N_5O_7P^{2-}}$ ($c=-14$), pyrophosphate $\mathrm{HO_7P_2^{3-}}$ ($c=-4$), each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ (checked for $m=4,6,8,16,18$).

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 6.2.1.2, medium-chain acyl-CoA ligase, ATP $+$ a medium-chain fatty acid $+$ CoA $=$ AMP $+$ diphosphate $+$ a medium-chain acyl-CoA; the Comments specify C4–C11 substrates (created 1961, modified 2011 and 2018; read 2026-11-30), <https://iubmb.qmul.ac.uk/enzyme/EC6/2/1/2.html>. EC 6.2.1.3, long-chain-fatty-acid–CoA ligase, gives the corresponding long-chain reaction (created 1961, modified 1989 and 2011), <https://iubmb.qmul.ac.uk/enzyme/EC6/2/1/3.html>.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, sections "Fatty acid β-oxidation" (the four steps with FAD and NAD⁺, and the carnitine transfer) and "Final balance sheets" (palmitate: 7 NADH, 7 FADH₂ and 8 acetyl-CoA, then 24 NADH, 8 FADH₂ and 8 GTP from the cycle, 108 ATP; the count for an even chain of $m$ carbons), a count that omits activation.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.3 "Fats and Fatty Acids", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.03%3A_Fats_and_Fatty_Acids>: attachment to CoA before oxidation, the carnitine exchange, the four reactions with FADH₂ and NADH, and very long chains beginning in peroxisomes.
- M. Tahri-Joutey, P. Andreoletti, S. Surapureddi, B. Nasser, M. Cherkaoui-Malki and N. Latruffe, *Mechanisms mediating the regulation of peroxisomal fatty acid beta-oxidation by PPARα*, International Journal of Molecular Sciences 22 (2021) 8969, <https://doi.org/10.3390/ijms22168969>, legend of Figure 1: acyl-CoA synthetases use CoASH and hydrolyze ATP to AMP and pyrophosphate.
- Z. Fu, T. S. Kern, A. Hellström and L. E. H. Smith, *Fatty acid oxidation and photoreceptor metabolic needs*, Journal of Lipid Research 62 (2021) 100035, <https://doi.org/10.1194/jlr.TR120000618>, section "Lipid as photoreceptor energy source": one palmitate yields 106 ATP, against 30–32 for glucose.
