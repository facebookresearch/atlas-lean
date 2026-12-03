# ATP yield of complete glucose oxidation under stated P/O values

Under stated P/O values for matrix NADH, for FADH₂ and for cytosolic NADH after its shuttle, complete oxidation of one glucose to six carbon dioxide yields $4+8p_{\mathrm N}+2p_{\mathrm F}+2p_{\mathrm c}$ ATP and consumes six $\mathrm{O_2}$. Different P/O choices give different totals; this is bookkeeping for the stated pathways, not a fixed yield of a cell.

**Setting.** One glucose is oxidized through the [net reaction of glycolysis](net-reaction-of-glycolysis.md) and twice through pyruvate dehydrogenase and the [citric acid cycle](net-reaction-of-the-citric-acid-cycle.md), and every reduced carrier formed is reoxidized by oxygen. Let $p_{\mathrm N}$ be the [P/O ratio](p-o-ratio.md) for NADH formed in the matrix, $p_{\mathrm F}$ that for FADH₂ (electrons entering at the ubiquinone level), and $p_{\mathrm c}$ the ATP obtained per NADH formed in the cytosol, which depends on the shuttle that carries its electrons into the matrix. GTP counts as ATP ([ATP-equivalent bookkeeping](atp-equivalent-count-of-a-reaction.md)), and every ATP counted is ATP made available outside the matrix. No intermediate leaves the pathways.

**Statement.** The ATP yield per glucose is

$$
Y=4+8\,p_{\mathrm N}+2\,p_{\mathrm F}+2\,p_{\mathrm c},
$$

and the oxygen consumed is $12$ oxygen atoms, six $\mathrm{O_2}$, one atom per reduced carrier.

1. With $p_{\mathrm N}=2.5$ and $p_{\mathrm F}=1.5$, evaluating the formula gives $Y=32$ at $p_{\mathrm c}=2.5$ and $Y=30$ at $p_{\mathrm c}=1.5$. These are parameter evaluations, not attributions of those parameter values to a particular shuttle mechanism.
2. With $p_{\mathrm N}=2.5$, $p_{\mathrm F}=1.5$ and $p_{\mathrm c}=2.25$, $Y=31.5$. This is Judge and Dodd's accounting for delivery to matrix NAD⁺ by a shuttle that moves one proton into the matrix per NADH.
3. The accounting in Betts et al., $p_{\mathrm N}=3$, $p_{\mathrm F}=2$, $p_{\mathrm c}=2$, gives $Y=36$.
4. The four ATP independent of the P/O values are the net two ATP of glycolysis and the two GTP of the cycle.

## Depends on

- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)
- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](p-o-ratio.md)

## Proof depends on

- [Net reaction of the citric acid cycle per acetyl-CoA and per glucose](net-reaction-of-the-citric-acid-cycle.md)
- [P/O ratio](p-o-ratio.md)

## Expansion

*Source status.* Judge and Dodd's balance sheet gives the carrier counts per glucose (8 matrix NADH, 2 cytosolic NADH, 4 ATP, 2 FADH₂) and evaluates them as $20+4.5+4+3=31.5$; the formula is that evaluation with the P/O values left as parameters. Betts et al. give the accounting totaling $36$. The evaluations $30$ and $32$ use $p_{\mathrm c}=1.5$ and $2.5$ in the formula and match the endpoints of the range quoted by Fu and coauthors; Fu's range does not specify those parameter choices or shuttle mechanisms.

*Arithmetic.* The per-glucose net reaction of the citric-acid-cycle page gives 2 ATP, 2 GTP, 2 cytosolic NADH, 8 matrix NADH and 2 FADH₂. Reoxidizing them gives $8p_{\mathrm N}+2p_{\mathrm F}+2p_{\mathrm c}$ further ATP, and each of the 12 electron pairs reduces one oxygen atom. The instances: $4+20+3+5=32$, $4+20+3+3=30$, $4+20+3+4.5=31.5$, $4+24+4+4=36$.

## Sources

- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "Final balance sheets": glucose gives 8 matrix NADH, 2 cytosolic NADH, 4 ATP and 2 FADH₂; with $2.5$ and $1.5$ and the malate–aspartate shuttle moving one proton into the matrix, which lowers cytosolic NADH to $2.25$, the total is $31.5$; the numbers are estimates that differ between textbooks.
- Z. Fu, T. S. Kern, A. Hellström and L. E. H. Smith, *Fatty acid oxidation and photoreceptor metabolic needs*, Journal of Lipid Research 62 (2021) 100035, <https://doi.org/10.1194/jlr.TR120000618>, section "Lipid as photoreceptor energy source": complete oxidation of one glucose yields 30–32 ATP.
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, Rice University (2022), Section 24.2, subsection "Electron Transport Chain", <https://openstax.org/books/anatomy-and-physiology-2e/pages/24-2-carbohydrate-metabolism>: about three ATP per NADH and two per FADH₂, two ATP spent moving glycolytic NADH into the mitochondria, and a total of 36.
- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, Rice University (2018), Section 7.4 "Oxidative Phosphorylation", subsection "ATP Yield", <https://openstax.org/books/biology-2e/pages/7-4-oxidative-phosphorylation>: the yield varies with proton pumping and with the shuttle that passes the electrons of cytosolic NADH to NAD⁺ or FAD inside the mitochondria, and intermediates are also used by other pathways.
