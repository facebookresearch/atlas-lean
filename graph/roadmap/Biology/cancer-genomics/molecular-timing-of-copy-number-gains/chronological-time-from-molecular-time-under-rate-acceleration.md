# Chronological time from molecular time under a mutation-rate acceleration

Let clonal point mutations accumulate in a lineage from fertilization ($t = 0$) to diagnosis at age $t_D > 0$ under a [two-rate clock](../two-rate-molecular-clocks/two-rate-clock.md): the rate is $r_0 > 0$ up to an onset age $t_a \in [0, t_D]$ and $a r_0$ after it, with $a \ge 1$. The [cumulative burden](../two-rate-molecular-clocks/cumulative.md) at a real age $t$ is

$$M(t) = \begin{cases} r_0 t, & t \le t_a, \\ r_0\big(t_a + a(t - t_a)\big), & t \ge t_a, \end{cases}$$

and an event at age $t$ has [molecular time](../two-rate-molecular-clocks/molecular-time.md) $T(t) = M(t)/M(t_D)$, the fraction of clonal mutations acquired before it. For a real $T$ put $\tau = T\,\big(t_a + a(t_D - t_a)\big)$; the [chronological time](../two-rate-molecular-clocks/chronological-time.md) of $T$ is

$$t(T) = \begin{cases} \tau, & \tau \le t_a, \\ t_a + (\tau - t_a)/a, & \tau \ge t_a. \end{cases}$$

Then:

1. $t(T(t)) = t$ for every real $t$, and $T(t(T)) = T$ for every real $T$;
2. $T(t) \in [0, 1]$ if and only if $t \in [0, t_D]$;
3. $t(T) \ge T\, t_D$ for every $T \in [0, 1]$, and $t(T) = T\, t_D$ for every $T \in [0, 1]$ if and only if $a = 1$, $t_a = 0$ or $t_a = t_D$;
4. for a [gain history](gain-history.md) with descendant counts $\delta_i \le B$ for a natural number $B \ge 1$, [final copy number](final-copies.md) $c_1$ and $A \ge 1$ [amplified copies](amplified.md), and for a per-copy mutation rate $\mu \ne 0$, let $E_m$ be the [expected count](expected-count.md) of mutations of multiplicity $m$ at the event time $T(t)$; then for every real $t$ the chronological time of the [timing closed form](timing-eq.md) is $t$:

    $$t\left(\frac{c_1 \sum_{m=2}^{B} E_m}{A \sum_{m=0}^{B} m\, E_m}\right) = t;$$

5. for tumours sampled at diagnosis and at relapse after an elapsed time $t_R > 0$ from diagnosis, with $n_D \ge 1$ mutations shared by both samples and $n_R$ private to the relapse, the [paired-sample estimate](../two-rate-molecular-clocks/paired-sample-acceleration.md) of the acceleration is

    $$\hat a = \frac{n_R}{n_D} \cdot \frac{t_D}{t_R}.$$

## Sources

- M. Gerstung, C. Jolly, I. Leshchiner et al., "The evolutionary history of 2,658 cancers", Nature 578 (2020), 122-128, <https://doi.org/10.1038/s41586-019-1907-7> (PMC7054212): Supplementary Information, §6.8 (not read; unverified), for the piecewise rate of the two-rate clock; main text, section on reconstructing the life history of tumours, and Supplementary Information, §6.1 (not read; unverified), for molecular time; Methods, section on real-time estimation of WGD and MRCA, for the paired-sample estimate of clause 5. The closed forms of $M$ and of $t(T)$, the inverse identities (clause 1), the interval correspondence (clause 2), the bound with its equality case (clause 3) and the composition with the timing closed form (clause 4) are derived here.
