# Constant relative mutability test for recent gene acquisition

**Setting.** Sites evolve i.i.d. under a substitution model. The correction $d=\mathrm{corr}(h)$ maps a normalized Hamming distance in its domain to expected substitutions per site, with inverse $\mathrm{corr}^{-1}$ on its image. For the source's Jukes–Cantor example, the finite correction uses $0\le h<3/4$ (equations (13)–(14)). Genes $g, g'$ have **constant relative mutability** (CRM) if their substitution rates keep a constant ratio $\rho = r_g/r_{g'}$ at all times (the universal-pacemaker approximation).

**Observation.** Under CRM with $\rho \neq 0$, the expected distance for $g'$ between two sequences is $\delta_{g'} = \mathrm{corr}(h_g)/\rho$.

**Lemma.** If $h_{g'} = \mathrm{corr}^{-1}(\delta_{g'})$ is the expected Hamming distance and $\hat h_{g'}$ the observed one over $n \ge 1$ sites, then, for every $\varepsilon > 0$,

$$\Pr\big(|h_{g'} - \hat h_{g'}| > \varepsilon\big) \le 2e^{-2n\varepsilon^2}.$$

**Theorem.** Let $g$ (length $n \ge 1$) be suspected of transfer between strains $S_1, S_2$; let $w$ be a witness gene present in $S_1, S_2$ and in two reference organisms $R_1, R_2$ that also carry $g$. With the expected Hamming distances $h_g(R), h_w(R), h_w(S)$ between the references and between the strains, and with $\mathrm{corr}(h_w(R)) \neq 0$, set

$$\delta_g(S) = \frac{\mathrm{corr}(h_g(R))}{\mathrm{corr}(h_w(R))}\,\mathrm{corr}(h_w(S)).$$

Under vertical inheritance with CRM, let $h_g(S)$ be the expected Hamming distance of $g$ between the strains and assume $\mathrm{corr}^{-1}(\mathrm{corr}(h_g(S)))=h_g(S)$. The observed distance $\hat h_g(S)$ then satisfies, for every $\varepsilon > 0$,

$$\Pr\big(|\hat h_g(S) - \mathrm{corr}^{-1}(\delta_g(S))| > \varepsilon\big) \le 2e^{-2n\varepsilon^2}.$$

## Remarks

The source's claims beyond the statement above. Sevillya, Adato and Snir use the three observed Hamming distances in place of their expectations to estimate $\delta_g(S)$, when the corrections and ratio are defined. They compare the observed strain distance for $g$ with the inverse correction of this plug-in estimate (Theorem 1 and Corollary 3, equations (11)–(12)). The bound above is for a fixed expected distance and does not control the error from estimating it this way.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

Expected substitutions equal rate times elapsed time, so CRM transfers a distance from one gene to another by dividing by $\rho$; the ratio is estimated on the reference pair, where $g$ is assumed vertical. Distances are compared in Hamming space because the observed Hamming distance is a mean of $n$ independent site indicators, to which Hoeffding's inequality applies directly. A gene recently acquired by transfer is markedly less diverged between the strains than the witness predicts, whereas a translocated gene has accumulated the full expected divergence; combining this with a significantly low synteny index separates transfer from rearrangement.

## Sources

- G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer: a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definition 1, Observation 3 (Eqs (7)–(8)), Lemma 2 (Eqs (9)–(10)), Theorem 1 (Eq (11)) and Corollary 3, <https://doi.org/10.1186/s12864-019-6395-5>, PMCID PMC7057450.
