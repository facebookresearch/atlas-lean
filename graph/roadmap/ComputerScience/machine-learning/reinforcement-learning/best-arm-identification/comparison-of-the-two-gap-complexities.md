# Comparison of the two gap complexities

Let $K \ge 2$ and consider a stochastic bandit with $K$ arms whose means have a unique largest one, attained by the arm
$i^*$, with the gaps $\Delta_i$ and the convention $\Delta_{i^*} = \min_{i \ne i^*} \Delta_i$ of the
[inverse-squared-gap complexity](inverse-squared-gap-complexity.md) $H_1 = \sum_{i=1}^K \Delta_i^{-2}$. Order the arms as
$(1), (2), \dots, (K)$ by nonincreasing mean, with $(1) = i^*$ and ties broken arbitrarily, so that
$\Delta_{(1)} = \Delta_{(2)} \le \Delta_{(3)} \le \dots \le \Delta_{(K)}$, and let

$$
H_2 = \max_{1 \le i \le K} \frac{i}{\Delta_{(i)}^2}, \qquad \overline{\log}(K) = \frac{1}{2} + \sum_{i=2}^{K} \frac{1}{i}
$$

be the [rank-weighted gap complexity](gap-complexity.md), in the
[convention that gives the best arm the smallest gap](gap-complexity-eq-source.md), and the
[harmonic normalizer](normalizer.md) of Successive Rejects. Then

$$
H_2 \le H_1 \le \overline{\log}(K)\, H_2 \le \log(2K)\, H_2.
$$

## Depends on

- [Inverse-squared-gap complexity of best-arm identification](inverse-squared-gap-complexity.md)
- [Rank-weighted gap complexity](gap-complexity.md)
- [Best-arm gap convention in ranked complexity](gap-complexity-eq-source.md)
- [Harmonic normalizer for Successive Rejects](normalizer.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

None. The source compares $H_1$ with each term $i \Delta_{(i)}^{-2}$ for the left inequality, and writes $H_1$ as
$\Delta_{(2)}^{-2} + \sum_{i=2}^K \frac{1}{i} \cdot i \Delta_{(i)}^{-2}$ for the right one. For the last inequality it
remarks that $\overline{\log}(K) \le \log(K) + \frac{1}{2} \le \log(2K)$ (Section 6.1, p. 10).

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the ordering of the arms, $H_1$, $H_2$ and inequality (1), $H_2 \le H_1 \le \log(2K) H_2$ (pp. 2–3), the definition of $\overline{\log}(K)$ (Figure 3, p. 5), and Section 6.1, the proof of $H_2 \le H_1 \le \overline{\log}(K) H_2$ and the bound $\overline{\log}(K) \le \log(2K)$ (p. 10).
