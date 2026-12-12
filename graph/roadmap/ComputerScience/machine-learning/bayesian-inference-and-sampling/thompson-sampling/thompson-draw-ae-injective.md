# No ties between Thompson draws

For every history $h$, the draws of distinct arms differ
almost surely:

$$\Pi_h\big(\{q \in \mathbb{R}^k : q_i \ne q_j \text{ for all arms } i \ne j\}\big) = 1,$$

including when two arms have the same success and failure counts.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (independent Beta samples and the arm of largest sample); the source does not state that ties have probability zero.
