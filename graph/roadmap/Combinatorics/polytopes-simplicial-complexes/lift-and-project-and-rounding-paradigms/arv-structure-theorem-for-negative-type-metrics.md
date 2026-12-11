# Arora–Rao–Vazirani structure theorem for negative-type metrics

Every well-spread $n$-point negative-type metric space embedded in the unit Euclidean ball contains two subsets of size $\Omega(n)$ whose pairwise $\ell_2^2$ distance is $\Omega(1 / \sqrt{\log n})$, achieving separation $\Omega(1 / \sqrt{\log n})$ rather than the $\Omega(1 / \log n)$ guarantee for general finite metrics.

Let $n \ge 2$ and let $v_1, \dots, v_n \in \mathbb{R}^d$ define an $n$-point $\ell_2^2$ (negative-type) semimetric satisfying:

1. (**Unit-ball bound**) $\|v_i\|_2 \le 1$ for all $i \in \{1, \dots, n\}$ (in particular $\|v_i - v_j\|_2^2 \le 4$ for all $i, j$).

2. (**Well-spread condition**) $\sum_{i=1}^n \sum_{j=1}^n \|v_i - v_j\|_2^2 \ge \gamma n^2$ for a constant $\gamma \in (0, 1]$.

Then there exist constants $c_1, c_2 > 0$ depending only on $\gamma$ and two subsets $S, T \subseteq \{1, \dots, n\}$ with $|S| \ge c_1 n$ and $|T| \ge c_1 n$ such that

$$
\|v_i - v_j\|_2^2 \ge \frac{c_2}{\sqrt{\log n}} \qquad \text{for all } i \in S \text{ and } j \in T.
$$

Moreover, given the vectors $v_1, \dots, v_n$, such subsets $S, T$ can be found in randomized polynomial time.

## Expansion

A complete expansion breaks this frontier geometric-rounding theorem into modular sub-results from Arora–Rao–Vazirani (2009) and Lee (2005):

- **Gaussian projection and antipodal pruning**: projecting onto a standard Gaussian vector $u \sim \mathcal{N}(0, I_d)$ and isolating antipodal sets $L_u = \{ i : \langle v_i, u \rangle \le -\sigma \}$ and $R_u = \{ j : \langle v_j, u \rangle \ge +\sigma \}$, then greedily deleting matched pairs $(i, j) \in L_u \times R_u$ with $\|v_i - v_j\|_2^2 < \Delta = c_2 / \sqrt{\log n}$.
- **Matching-cover and chaining lemma**: proving that if deletion exhausts $L_u$ and $R_u$ for a constant fraction of Gaussian directions $u$, then the matchings of short pairs ($\|v_i - v_j\|_2^2 < \Delta$) cover a constant fraction of points across Gaussian directions and chain into paths of $k = \Theta(\sqrt{\log n})$ consecutive steps advancing by $\Omega(k \sigma)$ along $u$, while the $\ell_2^2$ triangle inequality bounds the endpoint Euclidean distance by $\sqrt{k \Delta}$.
- **Gaussian concentration / measure concentration on the sphere**: bounding the probability that a random Gaussian projection of a vector of length at most $\sqrt{k \Delta}$ exceeds $\Omega(k \sigma)$ by $\exp(-\Omega(k \sigma^2 / \Delta))$, which rules out the deletion failure mode once $\Delta = c_2 / \sqrt{\log n}$.

## Depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Proof depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Sources

- S. Arora, S. Rao, and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5 (§3), <https://doi.org/10.1145/1502793.1502794>
- J. R. Lee, "On distance scales, embeddings, and efficient relaxations of the cut cone", *Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)*, 2005, 92–101, <https://dl.acm.org/doi/10.5555/1070432.1070446>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 15 (§15.4), <https://doi.org/10.1017/CBO9780511921735>
