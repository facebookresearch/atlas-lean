# Conditional entropy given a feature

For a probability mass function $p$ on a finite type
$\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the conditional entropy in bits of
$p$ given $X$ is

$$H(\Omega \mid X) = \sum_{b \in \beta} q_b \, H(\Omega_b),$$

where $q_b = \sum_{a : X(a) = b} p(a)$ is the probability that $X = b$ and $H(\Omega_b)$ is the
entropy of the block $\{a : X(a) = b\}$ (`blockEntropy`). The source's version: Li and Reidys
define it as $\sum_i q_i H(\Omega_i)$ over the values $x_i$ of a feature with finitely many values
on a discrete probability space.

## Sources

- T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information Theory*, arXiv:1909.05744 (2019), Appendix G.
