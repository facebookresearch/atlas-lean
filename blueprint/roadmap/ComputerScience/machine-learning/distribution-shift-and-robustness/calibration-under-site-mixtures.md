# Calibration under a change of site mixture

At a fixed score, pool with the proportions of sites **among encounters with that score**. Global site proportions need not be the right weights.

**Theorem.** Let $Y$ be binary and let the site $G$ and score $S\in[0,1]$ have finite ranges. Under any probability law $Q$, fix a score $s$ with $Q(S=s)>0$. Write $I_s=\{g:Q(G=g,S=s)>0\}$, $w_g(s)=Q(G=g\mid S=s)$ and $r_g(s)=Q(Y=1\mid G=g,S=s)$ for $g\in I_s$. Then

$$
Q(Y=1\mid S=s)-s=\sum_{g\in I_s}w_g(s)\bigl(r_g(s)-s\bigr).
$$

## Proof

Partition the event $\{Y=1,S=s\}$ by site. Divide each nonzero site's contribution by $Q(S=s)$, factor it into the cell rate times the cell's share of the bin, then subtract $s\sum_g w_g(s)=s$. Omit null cells; do not condition on them.

For transport from a second law $P$, substitute its rates only if each target-positive cell is source-positive and has the same event rate under both laws (same score rule, outcome and horizon). The target weights are still those of $Q$. If every contributing cell is calibrated, every such mixture is calibrated. Conversely, if a fixed vector of cell rates gives a calibrated average for **every** probability vector on those sites, put all weight on one site at a time. A single calibrated average does not imply this property.

## Worked check

At score $3/4$ the rates $3/5$ and $9/10$ average to $3/4$ under equal weights. With weights $3/4$ and $1/4$ they give $27/40$, not $3/4$. Even equal overall site sizes do not ensure equal weights *within* bins.

The [site reliability table](site-reliability-table.md) is the special case that puts equal mass on each observed row. The population identity does not require a table or independent observations.

## Depends on

None.

## Proof depends on

- [Total expectation over a finite-valued variable](../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md) inside the conditional law of the bin.

## Sources

- H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes* (2014), [§1.4.2, Law of Total Probability](https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php), applied inside the conditional probability law given the score.
- Vaicenavicius et al. (2019), [§3.1, Calibration functions](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf), specializes the conditional label distribution to a binary event.
