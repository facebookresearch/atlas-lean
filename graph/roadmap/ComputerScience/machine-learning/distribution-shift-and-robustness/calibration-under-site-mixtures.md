# Event probability within a score bin as a mixture over sites

At a fixed score, pool with the proportions of sites **among encounters with that score**. The law of total probability is applied inside the bin, not to the population before conditioning.

**Theorem.** Let $Y$ be binary (with measurable event $\{Y = 1\}$), let the site $G$ have measurable fibres and finite range, and let $S : \Omega \to \mathbb{R}$ be any measurable real score under a probability law $Q$ (dropping finiteness of the range of $S$ and $S \in [0, 1]$ is derived here). Fix $s$ with $Q(S=s)>0$. Let $I_s=\{g:Q(G=g,S=s)>0\}$, and for $g\in I_s$ write $w_g(s)=Q(G=g\mid S=s)$ and $r_g(s)=Q(Y=1\mid G=g,S=s)$. Then

$$
Q(Y=1\mid S=s)=\sum_{g\in I_s}w_g(s)r_g(s).
$$

## Sources

- H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes* (2014), [§1.4.2, Law of Total Probability](https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php): here the reference law is $Q(\cdot\mid S=s)$ and the partition is by site.
- Vaicenavicius et al. (2019), [§3.1, Calibration functions](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf), for the calibration interpretation of the conditional label distribution.
