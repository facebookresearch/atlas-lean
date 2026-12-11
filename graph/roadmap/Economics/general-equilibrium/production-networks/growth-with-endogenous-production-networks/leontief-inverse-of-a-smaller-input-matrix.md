# Leontief inverse of a smaller input matrix

Let $\alpha$ and $\beta$ be $n \times n$ matrices with $0 \le \beta_{ij} \le \alpha_{ij}$ for all $i, j$. Let $\theta < 1$ and $\epsilon \ge 0$ be such that, for every row $i$,

$$\sum_{j} \alpha_{ij} \le \theta \qquad \text{and} \qquad \sum_{j} (\alpha_{ij} - \beta_{ij}) \le \epsilon.$$

**Theorem.** The matrices $I - \alpha$ and $I - \beta$ are invertible. Their inverses $A = (I - \alpha)^{-1}$ and $B = (I - \beta)^{-1}$ satisfy, for every row $i$,

$$\sum_j B_{ij} \ge \sum_j A_{ij} - \frac{\epsilon}{(1 - \theta)^2}.$$

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, Lemma A2 and its proof, within the proof of Theorem 6, pp. 74–75. Entrywise-dominated case used in the proof of Theorem 6.
