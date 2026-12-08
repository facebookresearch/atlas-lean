# Credible static auctions are pay-as-bid

In the independent private values auction setting, if a protocol is credible and static, then for each bidder $i$ there is a function $\tilde b_i : \Theta_i \to \mathbb{R}$ such that, for almost every type profile, if $i$ wins at $(\theta_i, \theta_{-i})$ he pays $\tilde b_i(\theta_i)$.

## Proof sketch

Choose countably many opponent profiles $\theta^k_{-i}$ whose payments dominate every $\tilde t_i(\cdot, \theta_{-i})$ almost everywhere (the source's Lemma 1). If winners paid less than $\sup_k \tilde t_i(\theta_i, \theta^k_{-i})$ on a set $Q$ of positive measure, then for each $K$ charging the largest $g_K(\theta_i) = \max_{k \le K} \tilde t_i(\theta_i, \theta^k_{-i})$ of finitely many such payments on $Q$, and selling only when the maximizing profile also makes $i$ win, is a safe deviation. The real-valued $g_K$ increase in $K$ to $\sup_k \tilde t_i(\theta_i, \theta^k_{-i})$, so by the monotone convergence theorem the expected payment on $Q$ tends to the expected value of the supremum, which exceeds the expected payment $\tilde t_i$ on $Q$; so for $K$ large the deviation raises expected revenue.

## Depends on

- [Static auction protocols in the private values model](static-auction-protocols-in-the-private-values-model.md)
- [Credible protocols](credible-protocols.md)

## Proof depends on

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.1, Theorem 1 and its proof (with Lemma 1, a measurable-supremum lemma).
