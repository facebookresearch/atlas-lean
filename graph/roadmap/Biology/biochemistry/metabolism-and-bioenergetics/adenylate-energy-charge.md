# Adenylate energy charge

The adenylate energy charge of a sample is a ratio of its adenine nucleotide amounts that is $0$ for a pool of AMP alone, $\tfrac12$ for ADP alone and $1$ for ATP alone.

**Setting.** Fix a sample or a compartment. Let $a,d,m\ge0$ be the concentrations of ATP, ADP and AMP in it, in one common unit, each the total over the hydrogen-ion and magnesium species of that nucleotide, with $a+d+m>0$.

**Definition.** The adenylate energy charge is

$$
E(a,d,m)=\frac{a+\tfrac12\,d}{a+d+m}.
$$

**Properties.** $E$ is dimensionless and $0\le E\le1$. It equals $0$ when the pool is AMP alone ($a=d=0$), $\tfrac12$ when it is ADP alone, and $1$ when it is ATP alone ($d=m=0$).

The energy charge involves only the three adenine nucleotides. It contains no phosphate concentration and no standard Gibbs energy, both of which enter the [transformed Gibbs energy of ATP hydrolysis](atp-hydrolysis-gibbs-energy-at-stated-concentrations.md).

Measured values are empirical findings about particular cells, not part of the definition: the source reports an energy charge of about $0.8$ in growing *Escherichia coli*, declining slowly to about $0.5$ in stationary phase or carbon starvation; a later review reports values between $0.7$ and $0.95$ across many organisms under growth conditions.

## Depends on

None.

## Proof depends on

None.

## Expansion

$0\le a+\tfrac12d\le a+d+m$ for nonnegative $a,d,m$, so $0\le E\le1$; the three values are the definition evaluated at $(0,0,m)$, $(0,d,0)$ and $(a,0,0)$.

## Sources

- A. G. Chapman, L. Fall and D. E. Atkinson, *Adenylate energy charge in Escherichia coli during growth and starvation*, Journal of Bacteriology 108 (1971) 1072–1086, <https://doi.org/10.1128/jb.108.3.1072-1086.1971>. Abstract, read on the PubMed Central record PMC247190: the definition $[\mathrm{ATP}+\tfrac12\mathrm{ADP}]/[\mathrm{ATP}+\mathrm{ADP}+\mathrm{AMP}]$, the value of about $0.8$ during growth and the decline to about $0.5$.
- I. M. De la Fuente, J. M. Cortés, E. Valero, M. Desroches, S. Rodrigues, I. Malaina and L. Martínez, *On the dynamics of the adenylate energy system: homeorhesis vs homeostasis*, PLoS ONE 9 (2014) e108676, <https://doi.org/10.1371/journal.pone.0108676>. Introduction: the definition attributed to Atkinson (1967), a scalar index ranging between $0$ and $1$, the values $0$, $0.5$ and $1$ for pools of AMP, ADP and ATP alone, and the reported range $0.7$–$0.95$ under growth conditions.
