# Two-level Poisson SIR model with variable household sizes

Let $m$ be a positive integer and partition a closed population into $m$ households with positive integer sizes $n_1,\ldots,n_m$, not necessarily equal. Write $N=\sum_{i=1}^m n_i$. Fix nonnegative real rates $\lambda_L$ and $\lambda_G$ and a law for an almost surely finite nonnegative infectious period $T_I$. Assign each individual a copy of $T_I$. For every ordered pair of distinct individuals, assign a global Poisson contact process of rate $\lambda_G/N$ from the first individual to the second. For each such pair in the same household, also assign a local Poisson contact process of rate $\lambda_L$. All periods and contact processes are mutually independent. A specified nonempty set is infected at time zero, and everyone else is susceptible. Upon infection, an individual becomes infectious immediately and uses its outgoing contact processes on the time interval from infection up to, but not including, removal at the end of its assigned period. A contact with a susceptible recipient infects that recipient immediately. Contacts with other recipients have no effect, and removed individuals cannot be infected again.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Ball, D. Mollison and G. Scalia-Tomba, Epidemics with two levels of mixing, Annals of Applied Probability 7 (1997), 46–89, Section 1.1, p. 47, and Section 3.1, pp. 56–57. https://doi.org/10.1214/aoap/1034625252
