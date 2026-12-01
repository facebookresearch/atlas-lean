# Clearing with bankruptcy costs, fire sales and cross-holdings

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): banks with liquid holdings $r$, illiquid holdings $s$, relative liabilities $\Pi$, total liabilities $\bar p$, cross-holdings $C$ with $\sum_j C_{ij} < 1$, liquidation fractions $\lambda$ and order indicators $I$, bankruptcy fractions $\alpha, \beta$, and a positive continuous decreasing inverse demand function $f$ with $f(0) = q_0$ and $q_{\min} = f(\sum_i s_i)$.

**Theorem.**

1. For all $p \in \mathbb{R}^n_+$ and $q > 0$, the essential net worths vector $w^*(p, q)$ exists and is unique, and it is non-decreasing in $p$ and in $q$.
2. With $w^*(p, q)$ the essential net worths vector of part 1, the map $\Phi(p, q) = (\chi(p, q), f(\theta(p, q)))$ maps the complete lattice $[0, \bar p] \times [q_{\min}, q_0]$ into itself and is monotone. Hence there are a greatest and a least price-payment equilibrium $(p^+, q^+)$ and $(p^-, q^-)$, with $(p^-, q^-) \le (p^*, q^*) \le (p^+, q^+)$ for every equilibrium $(p^*, q^*)$.
3. A generalized fictitious default algorithm, which starts from full payment $(\bar p, q_0)$ and alternately updates the default set and solves for the maximal payments and price given that set, produces a decreasing sequence that reaches the greatest equilibrium in at most $n + 1$ iterations.

See Remark 3.3 and the example in Appendix 1 of the source.

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the model, essential net worths and price-payment equilibria.
- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): the special case without bankruptcy costs, fire sales and cross-holdings.

## Proof depends on

- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- The Knaster–Tarski fixed-point theorem, from the Knaster–Tarski fixed-point theorem card under Order (fixed points and domain theory), whose pages state that the least fixed point $\operatorname{lfp} f$ and the greatest fixed point $\operatorname{gfp} f$ of a monotone self-map $f$ of a complete lattice are the least and the greatest fixed points, and that $f \mapsto \operatorname{lfp} f$ and $f \mapsto \operatorname{gfp} f$ are monotone; applied to $\Phi$ on $[0, \bar p] \times [q_{\min}, q_0]$ (part 2).
- Existence, uniqueness and monotonicity of the essential net worths vector (Lemma 2.2 of the source, part 1), from a contraction or monotone-iteration argument for $\Psi$ using $\sum_j C_{ij} < 1$.
- Termination of the generalized fictitious default algorithm in at most $n + 1$ iterations (Theorem 3.5 of the source, part 3).

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Section 2 (the model, Definition 2.1, Lemma 2.2, Definition 2.3), Section 3 (Lemma 3.1, Theorem 3.2, Remark 3.3, Algorithm 3.4, Theorem 3.5).
- R. Cifuentes, G. Ferrucci and H. S. Shin, “Liquidity risk and contagion”, *Journal of the European Economic Association* 3(2–3) (2005), 556–566, <https://doi.org/10.1162/jeea.2005.3.2-3.556>: fire sales under capital requirements.
