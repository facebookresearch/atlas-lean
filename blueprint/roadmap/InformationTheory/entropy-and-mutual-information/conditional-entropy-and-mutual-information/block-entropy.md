# Entropy of a block of a feature

Let $p$ be a probability mass function on a finite type
$\alpha$, let $X : \alpha \to \beta$, let $b \in \beta$, and let
$q_b = \sum_{a : X(a) = b} p(a)$ be the probability that $X = b$. The entropy in bits of the block
$\Omega_b = \{a : X(a) = b\}$ is the Shannon entropy of the renormalized law
$a \mapsto p(a) / q_b$ on it,

$$H(\Omega_b) = -\sum_{a : X(a) = b} \frac{p(a)}{q_b} \log_2 \frac{p(a)}{q_b},$$

with $x / 0$ read as $0$ and $0 \log_2 0$ read as $0$. The source's version: Li and Reidys take
the entropy of the induced distribution $p(a) / q_b$ on a block, which needs $q_b > 0$.

## Sources

- T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information Theory*, arXiv:1909.05744 (2019), Section 2.3 and Appendix G (the induced spaces $\Omega_i$).
