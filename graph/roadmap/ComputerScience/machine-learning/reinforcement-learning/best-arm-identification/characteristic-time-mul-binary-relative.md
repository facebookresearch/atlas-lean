# Bernoulli fixed-confidence sample floor

Let every arm have an interior success
probability and let one arm have strictly largest mean. Suppose the same sampling policy,
stopping rule $\tau$ and recommendation are $\delta$-correct on every such instance, where
$0\lt \delta<1/2$. Then the expected number of samples on the specified instance $\mu$ is at least
$T^*(\mu)d(\delta,1-\delta)$, with $T^*$ the Bernoulli identification characteristic time and
$d$ binary relative entropy in nats. Infinite expected sample sizes are included.

## Sources

- A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027, Theorem 1 (PDF p. 3) and equation (1) (PDF p. 4). [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). The source states the bound for $0<\delta<1$ for sampling rules that are functions of past observations (Section 1, PDF p. 1); this theorem allows randomized policies and is stated for $0<\delta<1/2$.
