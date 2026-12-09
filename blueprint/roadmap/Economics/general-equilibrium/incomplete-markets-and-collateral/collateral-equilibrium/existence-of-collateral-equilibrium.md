# Existence of collateral equilibrium

**Theorem.** Every [economy with collateralized securities](economy-with-collateralized-securities.md) satisfying Assumptions 1–3 has a collateral equilibrium.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

None.

## Proof sketch

The source's proof (its Appendix) proceeds as follows:

- fix price levels $\beta_s > 0$ for each spot;
- for each $\rho > 0$, replace each promise $A^j$ by $A^j + \rho$, which gives an auxiliary economy whose securities always deliver a positive amount when the collateral has value;
- bound security purchases and sales to obtain truncated budget sets and demands, and an aggregate excess demand correspondence with nonempty compact convex values that is upper hemicontinuous;
- for each $\epsilon > 0$, apply Kakutani's fixed point theorem to a correspondence on a compact convex set of normalized prices bounded away from the boundary;
- let $\epsilon \to 0$ through nested nonempty compact sets of fixed points, and show that the truncation does not bind, so that the limit is an equilibrium of the auxiliary economy;
- let $\rho \to 0$ along a convergent subsequence, and show that the limit prices stay in the interior and the limit plans form a collateral equilibrium.

A proof must write out each step, including the continuity of the budget correspondence where promises can vanish, and the limit argument. It must also state or cite the fixed-point theorem it uses, with that theorem's exact hypotheses.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 3, Theorem 1, p. 454, and its proof in Section 9 (Appendix), pp. 486–491.
