# Household branching process with size-biased household sizes

Fix the local rate $\lambda_L$, the global rate $\lambda_G$, and the infectious-period law of the two-level Poisson household SIR model. Let $(h_k)_{k\ge 1}$ be a probability mass function on positive household sizes, with finite mean $b=\sum_{k\ge 1}k h_k$. Define $\pi_k=k h_k/b$ for $k\ge 1$, the size law seen when sampling an individual rather than a household. Start generation zero with one household. For each household in the branching process, including the initial household, draw its size $K$ independently from $(\pi_k)_{k\ge 1}$. Conditional on $K=k$, run a local epidemic with one uniformly chosen member initially infectious and the other $k-1$ members susceptible, using only local contacts. Give each member a Poisson clock of rate $\lambda_G$, independent of all other clocks, local contact processes, infectious periods and size draws. Run a member's clock only during that member's infectious period, if infected. Each clock event creates one distinct child household in the next generation. Each child repeats this construction with independent randomness. A household's offspring count is the total number of clock events from all cases in its local epidemic, including the initial case.

## Depends on

- [Two-level Poisson SIR model with variable household sizes](two-level-poisson-household-sir.md)

## Proof depends on

None.

## Sources

- F. Ball, D. Mollison and G. Scalia-Tomba, Epidemics with two levels of mixing, Annals of Applied Probability 7 (1997), 46–89, Section 1.1, p. 47 (household size seen by a random individual), Section 2.3, p. 53 (size-biased clump sampling), Section 3.3.1, p. 60 (equal-size household branching construction), and Section 3.5 (unequal-size extension). https://doi.org/10.1214/aoap/1034625252
- L. Pellis, F. Ball and P. Trapman, Reproduction numbers for epidemic models with households and other social structures. I. Definition and calculation of $R_0$, Mathematical Biosciences 235 (2012), 85–97, Section 2.3. https://doi.org/10.1016/j.mbs.2011.10.009
