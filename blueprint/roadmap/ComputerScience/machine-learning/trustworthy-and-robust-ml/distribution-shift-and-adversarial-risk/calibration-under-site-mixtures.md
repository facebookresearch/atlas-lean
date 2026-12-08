# Event probability within a score bin as a mixture over sites

At a fixed score, pool with the proportions of sites **among encounters with that score**. The law of total probability is applied inside the bin, not to the population before conditioning.

**Theorem.** Let $Y$ be binary and let the site $G$ and score $S\in[0,1]$ have finite ranges under a probability law $Q$. Fix $s$ with $Q(S=s)>0$. Let $I_s=\{g:Q(G=g,S=s)>0\}$, and for $g\in I_s$ write $w_g(s)=Q(G=g\mid S=s)$ and $r_g(s)=Q(Y=1\mid G=g,S=s)$. Then

$$
Q(Y=1\mid S=s)=\sum_{g\in I_s}w_g(s)r_g(s).
$$

## Proof

Work under the conditional law given $S=s$. Its positive-mass site cells partition the bin up to a null set. The term for each site is its probability times the event probability conditional on that site. Equivalently, partition $\{Y=1,S=s\}$ by site and divide by $Q(S=s)$. No rate is needed for a null cell.

## Expansion: what this implies for calibration

The following are deductions from the mixture, not extra clauses of the theorem. Subtract $s$ from both sides and use $\sum_{g\in I_s} w_g(s)=1$: the pooled calibration gap is the weighted average of the gaps $r_g(s)-s$. Every mixture of calibrated cells is calibrated. Conversely, if the same fixed rates yield a calibrated average for **every** weight vector on those sites, concentrate the weight on each site in turn. One weight vector alone does not suffice.

To transport the calculation from a source law $P$, use source rates only if every target-positive cell is source-positive and its event rate is unchanged; the score rule, outcome and horizon must still mean the same thing. Use the **target's within-bin weights**, not its overall site proportions.

## Worked check

At score $3/4$ the rates $3/5$ and $9/10$ average to $3/4$ under equal weights. With weights $3/4$ and $1/4$ they give $27/40$. The [site reliability table](site-reliability-table.md) is the special case that puts equal mass on each observed row. The population identity does not require a table or independent observations.

## Depends on

None.

## Proof depends on

- [Total expectation over a finite-valued variable](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md), for the event indicator in the conditional law of the bin.

## Sources

- H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes* (2014), [§1.4.2, Law of Total Probability](https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php): here the reference law is $Q(\cdot\mid S=s)$ and the partition is by site.
- Vaicenavicius et al. (2019), [§3.1, Calibration functions](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf), for the calibration interpretation of the conditional label distribution.
