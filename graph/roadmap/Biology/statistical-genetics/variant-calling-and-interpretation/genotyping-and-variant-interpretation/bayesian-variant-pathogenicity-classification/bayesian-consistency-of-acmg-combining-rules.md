# Bayesian consistency of the ACMG/AMP combining rules

**Setting.** Use the [exponentially scaled odds of pathogenicity](exponentially-scaled-odds-of-pathogenicity.md) model with $X = 2$, $O_{\mathrm{VSt}} = 350$ and prior $P_0 = 0.10$. Each qualitative ACMG/AMP combining rule (a count of evidence items at each strength) then has a combined odds $O_P = 350^{e}$ and a posterior $\mathrm{Post}_P = O_P P_0/((O_P-1)P_0+1)$. For the pathogenic and likely-pathogenic rules, which use pathogenic evidence only, $e = N_{\mathrm{Su}}/8 + N_{\mathrm M}/4 + N_{\mathrm{St}}/2 + N_{\mathrm{VSt}}$. For the benign and likely-benign rules, which use benign evidence only, the exponent is negative, $e = -N_{\mathrm{BSu}}/8 - N_{\mathrm{BSt}}/2$ with $N_{\mathrm{BSu}}, N_{\mathrm{BSt}}$ the numbers of benign supporting and benign strong items (the source's equation 2, OP = O_PVSt^(−N_BSu/X³ − N_BSt/X)). The stand-alone benign criterion BA1 is excluded from the model. A rule is consistent if its posterior falls in the band of the class it assigns: $>0.99$ pathogenic, $[0.900, 0.99]$ likely pathogenic, $[0.001, 0.10)$ likely benign and $<0.001$ benign (by the source, a likely benign combination would have a Post_P from 0.001 up to <0.10, and its one benign category a Post_P <0.001).

**Proposition.** Under this calibration:

- The ACMG/AMP *pathogenic* rule "two strong items" has $e = 1$, $O_P = 350$ and

$$\mathrm{Post}_P = \frac{35}{35.9} \approx 0.975,$$

so it reaches only the likely-pathogenic band.
- The *likely pathogenic* rule "one very strong and one moderate item" has $e = 5/4$, $O_P = 350^{5/4} \approx 1514$ and $\mathrm{Post}_P \approx 0.994$, so it reaches the pathogenic band.
- The likely-pathogenic rules "one strong and one moderate", "one strong and two supporting", "three moderate", "two moderate and two supporting" and "one moderate and four supporting" all have $e = 3/4$ and $\mathrm{Post}_P \approx 0.90$, at the lower edge of their band; the remaining pathogenic rules (for example one very strong plus one strong, $e = 3/2$) give $\mathrm{Post}_P \ge 0.994$.
- The benign rule "two benign strong items" has $e = -1$ and $\mathrm{Post}_P \approx 3.2 \times 10^{-4} < 0.001$. The likely-benign rules "one benign strong and one benign supporting item" ($e = -5/8$, $\mathrm{Post}_P \approx 0.0028$) and "two benign supporting items" ($e = -1/4$, $O_P = 350^{-1/4} \approx 0.23$, $\mathrm{Post}_P \approx 0.025$) fall in $[0.001, 0.10)$. All three are consistent.

Thus, of the 18 ACMG/AMP combining rules, BA1 is a stand-alone criterion outside the model, and under this calibration only these two of the remaining 17 (pathogenic rule (ii) and likely pathogenic rule (i)) are inconsistent with the Bayesian framework. (The five rules (ii)–(vi) with $e = 3/4$ give $350^{3/4} \approx 80.92$ and $\mathrm{Post}_P \approx 0.8999$, which count as consistent after rounding to three decimals ($0.900 \in [0.900, 0.99]$) as in the source.)

## Remarks

The source's claims beyond the statement above. On the exponent and the calibration (Methods): the exponent *X* turned out to have a single optimal value, at which many pairs of *OPVSt* and Prior_P satisfy these criteria for the great majority of the combining rules; Table 1 computes several Post_P's with *X*=2.0, a Prior_P of 0.10 and *OPVSt* = 350, other combinations having been computed without the data being shown. On other calibrations (Results, after Figure 1): larger *OPVSt* widens the set of Prior_P values over which a Bayesian reading works, so that with *OPVSt* = 350 the reading fits Prior_P's from 0.10 to 0.32, and for every (Prior_P, *OPVSt*) pair given there the combining rules were broadly consistent; but no pair of Prior_P and *OPVSt* the authors could find makes every one of the 18 rules consistent internally, and they judge the ACMG/AMP framework to be to some degree internally inconsistent.

## Sources

- S. V. Tavtigian, M. S. Greenblatt, S. M. Harrison et al., "Modeling the ACMG/AMP variant classification guidelines as a Bayesian classification framework", Genetics in Medicine (2018), Results and Table 1, <https://doi.org/10.1038/gim.2017.210> (PMC6336098).
