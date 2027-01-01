# Threshold for epidemics with two levels of mixing

In the households SIR epidemic, individuals are grouped into small households; the contact rate between two members of the same household is $\lambda_H$, the contact rate between two individuals of different households is $\lambda_G/n$, and infectious periods are i.i.d. with mean $1/\gamma$. Britton (2010, Section 5), summarizing Ball, Mollison and Scalia-Tomba (1997), explains that external infections in the early phase nearly always hit previously uninfected households, so that, treating households as individuals, the early epidemic is approximated by a branching process; its reproduction number is $R^* = (\lambda_G/\gamma)\,\mu_H$, where $\mu_H$ is the mean size of a within-household outbreak in a household whose size has the size-biased distribution, and major outbreaks are possible only if $R^* > 1$. Pellis, Ball and Trapman (2012, Section 2.3) describe the same [household reproduction number](../household-r.md) as the offspring mean of the household-level branching process, whose generations consist of households reached from the local epidemics of the previous generation.

## Depends on


- [Household R](../household-r.md)
- [Two-level Poisson SIR model with variable household sizes](two-level-poisson-household-sir.md)
- [Household branching process with size-biased household sizes](size-biased-household-branching-process.md)

## Proof depends on


- [Galton–Watson extinction criterion](../../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)
- [Combining the two within-household contact rates preserves the epidemic law](combine-within-household-contact-rates.md)
- [Survival of the household process iff `R₀ > 1`](../extinction-prob-lt-one-iff.md)

## Expansion

1. Specify the assumptions on household sizes and their empirical distribution as the number of households grows. Match the contact-rate conventions for this limit, including the case $\lambda_H=0$ when $\lambda_G>0$, where the finite-population rate conversion does not apply in reverse.
2. Derive the offspring mean $R^*=(\lambda_G/\gamma)\mu_H$ for the size-biased household branching process, with $1/\gamma$ the mean infectious period and $\mu_H$ the mean local outbreak size including its initial case. Verify the hypotheses of the linked Galton–Watson extinction criterion for this offspring law and apply it.
3. State and prove the coupling of the early finite epidemic with the household branching process as the number of households tends to infinity, including the initial conditions and the range over which the coupling holds.
4. Give separate statements for the major-outbreak threshold in the finite-epidemic limit, the limiting probability of a major outbreak, the law of large numbers for final size conditional on a major outbreak, and the corresponding central limit theorem. Specify the major-outbreak event and the hypotheses of each limit.

## Sources

- T. Britton, Stochastic epidemic models: a survey, Math. Biosci. 225 (2010), 24–35, Section 5 (households). <https://arxiv.org/abs/0910.4443>
- L. Pellis, F. Ball and P. Trapman, Reproduction numbers for epidemic models with households and other social structures. I. Definition and calculation of $R_0$, Math. Biosci. 235 (2012), 85–97, Section 2.3. <https://doi.org/10.1016/j.mbs.2011.10.009>
- Original result: F. Ball, D. Mollison and G. Scalia-Tomba, Epidemics with two levels of mixing, Ann. Appl. Probab. 7 (1997), 46–89. <https://doi.org/10.1214/aoap/1034625252> The threshold $R^* = (\lambda_G/\gamma)\mu_H$ follows Britton (2010, Section 5).
