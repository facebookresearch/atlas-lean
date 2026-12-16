# Probability matching of Bernoulli Thompson sampling

For $k \ge 1$ arms, every history
$h$ of $t$ rounds and every arm $i$, the policy plays $i$ with the probability that the draw of
$i$ is strictly larger than the draw of every other arm:

$$\pi_t(\{i\} \mid h) = \Pi_h(\{q \in \mathbb{R}^k : q_j < q_i \text{ for all } j \ne i\}).$$

Here $\pi_t(\cdot \mid h)$ is the kernel of `thompsonSampling` after $h$, and
$\Pi_h = \bigotimes_j \mathrm{Beta}(1 + s_j(h), 1 + (n_j(h) - s_j(h)))$, where $s_j(h)$ and
$n_j(h)$ are the success and pull counts of arm $j$; every reward other than $1$ counts as a
failure.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:3) (play an arm according to its posterior probability of being the best arm, by sampling every arm and playing the largest sample) and Algorithm 1 (p. A:4); the source does not state this identity with a fixed tie rule.
