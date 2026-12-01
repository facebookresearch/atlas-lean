# Idealized exponential PCR amplification

If every cycle of a polymerase chain reaction multiplies the amount of amplicon by the same PCR efficiency $E\in[1,2]$ (the fold increase per cycle), then after $c$ cycles the amount is $N_0E^c$. Then the cycle at which a threshold $N_t$ is reached is $\log(N_t/N_0)/\log E$, and threshold cycles of two templates amplified with the same efficiency and measured in a common unit give the ratio of their starting amounts as $E^{\Delta C_t}$.

**Setting.** Let $N_0>0$ be the starting amount of a target sequence (copies, or any unit proportional to them, such as baseline-corrected fluorescence) and $E$, which the cited sources call the PCR (amplification) efficiency, the fold increase of amplicon per cycle, $1\le E\le2$. $E=2$ is exact doubling, which the sources call 100% efficiency; percent efficiencies quoted this way correspond to $E-1$ in percent. The idealized model is the recurrence

$$N_{c+1}=E\,N_c\qquad(c=0,1,2,\dots),$$

taken to hold over the cycles considered (the exponential phase). For a threshold one extends $N$ to real $c\ge0$ by $N(c)=N_0E^c$.

**Statement.**

1. $N_c=N_0E^c$ for every cycle number $c$; for $E=2$, $N_c=2^cN_0$.
2. If $E>1$ and $N_t\ge N_0$, the threshold cycle $C_t$, the unique real $c\ge0$ with $N(c)=N_t$, is

$$C_t=\frac{\log(N_t/N_0)}{\log E},\qquad\text{equivalently}\qquad N_0=N_t\,E^{-C_t}.$$

3. For two templates A and B amplified with the same efficiency $E>1$, with $N$ measured in one common unit for both (the same constant of proportionality to copies) and read at the same threshold, $N_{0,\mathrm A}/N_{0,\mathrm B}=E^{\,C_{t,\mathrm B}-C_{t,\mathrm A}}$. With different efficiencies $E_{\mathrm A}\neq E_{\mathrm B}$, under the same common-unit and common-threshold conditions, the ratio is $N_{0,\mathrm A}/N_{0,\mathrm B}=E_{\mathrm B}^{C_{t,\mathrm B}}/E_{\mathrm A}^{C_{t,\mathrm A}}$ and not $E^{\Delta C_t}$ for any single $E$ in general.
4. For a dilution series of one template at fixed $E>1$ and threshold, $C_t$ is an affine function of $\log_{10}N_0$ with slope $-1/\log_{10}E$, so $E=10^{-1/\text{slope}}$.

The recurrence is an idealization. Real reactions follow it only in an exponential phase. Outside that phase the per-cycle increase is not constant and the reaction levels off into a plateau phase; efficiencies can differ between templates; and a fluorescence signal per copy can differ between amplicons, so equal fluorescence thresholds need not mean equal amounts. An error in the subtracted baseline biases the efficiency estimated from the data. The statements hold for the model, and for data only to the extent that the model holds over the cycles used.

## Context

Undergraduate molecular biology. Item 3 with $E=2$ is the rule "one cycle earlier means twice as much template"; the dependence of the ratio on $E$ raised to the threshold cycle is why small errors in assumed efficiencies cause large errors in relative quantification.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 by induction. Item 2: for $E>1$, $c\mapsto N_0E^c$ is a strictly increasing bijection of $[0,\infty)$ onto $[N_0,\infty)$, and taking logarithms of $N_0E^c=N_t$ gives the formula. Item 3: divide the two expressions $N_0=N_tE^{-C_t}$. Item 4: $C_t=\log_{10}N_t/\log_{10}E-\log_{10}N_0/\log_{10}E$. A formal counterpart fixes $N_0,E,N_t$ as reals with the stated bounds and states items 1–4 about the function $c\mapsto N_0E^c$; nothing about reaction chemistry enters.

## Sources

- J. M. Ruijter, C. Ramakers, W. M. H. Hoogaars, Y. Karlen, O. Bakker, M. J. B. van den Hoff and A. F. M. Moorman, "Amplification efficiency: linking baseline and bias in the analysis of quantitative PCR data", *Nucleic Acids Research* 37(6) (2009) e45, <https://doi.org/10.1093/nar/gkp045>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2665230/>, Box 1, Equations 1, 2, 3A–3D and 5 (amount after $c$ cycles is $N_0E^c$ with $E$ between 1 and 2, 2 meaning 100% efficiency; inversion at a threshold with a fractional $C_t$; ratios of starting concentrations, with the equal-efficiency requirement; efficiency as the per-cycle increase, constant in the exponential phase) and the text on baseline-induced bias.
- M. W. Pfaffl, "A new mathematical model for relative quantification in real-time RT–PCR", *Nucleic Acids Research* 29(9) (2001) e45, <https://doi.org/10.1093/nar/29.9.e45>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC55695/>, Results (efficiency from the slope of crossing point against log input, $E=10^{-1/\text{slope}}$) and the relative expression ratio built from target- and reference-specific efficiencies.
- OpenStax, *Biology 2e* (2018), Section 17.1 "Biotechnology", subsection on nucleic acid fragment amplification by polymerase chain reaction (what PCR is used for), <https://openstax.org/books/biology-2e/pages/17-1-biotechnology>.
