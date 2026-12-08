# Bounding programs for the optimal auction problem

In the [optimal auction problem](the-optimal-multi-good-auction-problem-with-unknown-information.md), for every $k \in \mathbb N$,

$$
W(19) \ge W(\text{MIN-P}) \ge W(\text{MAX-G}) \ge W(18).
$$

## Proof sketch

As for [the general bounds](the-local-bounding-programs-bound-the-maximum-guarantee-and-minimum-potential.md): the minimum revenue of a mechanism on $X(k)$ over Bayes correlated equilibria is a bounded feasible linear program whose dual, restricted to multiplier $k - 1$ on local upward obedience constraints, gives the inner program of (18); and the maximum revenue over incentive compatible, individually rational direct mechanisms, relaxed to local downward truthtelling and the lowest participation constraint and priced into the objective, sums by parts to the inner program of (19).

## Depends on

- [The optimal multi-good auction problem with unknown information](the-optimal-multi-good-auction-problem-with-unknown-information.md)

## Proof depends on

- [The local bounding programs bound the maximum guarantee and minimum potential](the-local-bounding-programs-bound-the-maximum-guarantee-and-minimum-potential.md)

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 5.1 (p. 1417).
- Benjamin Brooks and Songzi Du, Supplement to "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica Supplementary Material (2024), Appendix B.2, Theorem 3 and its proof (pp. 5–7).
