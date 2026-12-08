# Robust multi-good auctions have no duality gap

In the [optimal auction problem](the-optimal-multi-good-auction-problem-with-unknown-information.md), the bounding programs are tight and there is no duality gap:

$$
\lim_{k \to \infty} W(19) = W(\text{MIN-P}) = W(\text{MAX-G}) = \lim_{k \to \infty} W(18).
$$

## Proof sketch

By [independence of potential-minimizing signals](finite-potential-bounds-force-independent-signals.md), (19) reduces to a linear program whose dual (21) is in allocations $q$, a function $\Lambda$ and multipliers $\lambda$, with local downward derivatives of $q$; by the [balance condition](balanced-aggregate-excess-growth.md), (18) is equivalent to the same program (28) with local upward derivatives. Optimal multipliers are bounded uniformly in $k$, using full support of $\mu$. Averaging translates of an optimal allocation by at most $h(k)$ steps, with $h(k) \to \infty$ and $h(k)/k \to 0$, gives an almost optimal and almost continuous allocation by concavity of the partially optimized value; shifting it up one step and rescaling makes it feasible for (28) with a loss that vanishes as $k \to \infty$. [The bounds](bounding-programs-for-the-optimal-auction-problem.md) then squeeze both limits to the common value.

## Depends on

- [The optimal multi-good auction problem with unknown information](the-optimal-multi-good-auction-problem-with-unknown-information.md)

## Proof depends on

- [Bounding programs for the optimal auction problem](bounding-programs-for-the-optimal-auction-problem.md)
- [Finite potential bounds force independent signals](finite-potential-bounds-force-independent-signals.md)
- [Balanced aggregate excess growth](balanced-aggregate-excess-growth.md)

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 5.2, Theorem 2 (p. 1422); proof in Appendix A.2, Lemmas 3–4 (pp. 1431–1436), using Propositions 1–2 (pp. 1418–1421).
