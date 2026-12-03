# Clearing with bankruptcy costs, fire sales and cross-holdings

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): banks with liquid holdings $r$, illiquid holdings $s$, relative liabilities $\Pi$, total liabilities $\bar p$, cross-holdings $C$ with $\sum_j C_{ij} < 1$, liquidation fractions $\lambda$ with $\lambda_i > 0$ for every bank $i$ and order indicators $I$, bankruptcy fractions $\alpha, \beta$, and a positive continuous decreasing inverse demand function $f$ with $f(0) = q_0$ and $q_{\min} = f(\sum_i s_i)$.

**Theorem.** With $w^*(p, q)$ the essential net worths vector of [essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md) and $\Phi(p, q) = (\chi(p, q), f(\theta(p, q)))$ as in [the price-payment map](price-payment-map-is-a-monotone-self-map.md), there are a greatest and a least price-payment equilibrium $(p^+, q^+)$ and $(p^-, q^-)$, with $(p^-, q^-) \le (p^*, q^*) \le (p^+, q^+)$ for every equilibrium $(p^*, q^*)$.

*Proof.* The set $\mathcal{D} = [0, \bar p] \times [q_{\min}, q_0]$, ordered componentwise, is a complete lattice: it is a product of closed intervals, and every subset has a supremum and an infimum taken coordinatewise. By [the price-payment map theorem](price-payment-map-is-a-monotone-self-map.md), $\Phi$ is a monotone self-map of $\mathcal{D}$, and the price-payment equilibria are its fixed points. By the Knaster–Tarski fixed-point theorem, $\Phi$ has a greatest fixed point $(p^+, q^+) = \operatorname{gfp} \Phi$ and a least fixed point $(p^-, q^-) = \operatorname{lfp} \Phi$, and every fixed point lies between them.

See Remark 3.3 and the example in Appendix 1 of the source.

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the model, essential net worths and price-payment equilibria.
- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): the special case without bankruptcy costs, fire sales and cross-holdings.

## Proof depends on

- [Price-payment map is a monotone self-map](price-payment-map-is-a-monotone-self-map.md): $\Phi$ maps $[0, \bar p] \times [q_{\min}, q_0]$ into itself and is monotone.
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md) and [the least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md): applied to $\Phi$ on the complete lattice $\mathcal{D}$.
- The complete-lattice property of $\mathcal{D}$ is checked on the page.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Section 2 (the model, Definition 2.1, Lemma 2.2, Definition 2.3), Section 3 (Theorem 3.2 and its proof in the section “Proofs”, Remark 3.3), for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$.
- R. Cifuentes, G. Ferrucci and H. S. Shin, “Liquidity risk and contagion”, *Journal of the European Economic Association* 3(2–3) (2005), 556–566, <https://doi.org/10.1162/jeea.2005.3.2-3.556>: fire sales under capital requirements.
