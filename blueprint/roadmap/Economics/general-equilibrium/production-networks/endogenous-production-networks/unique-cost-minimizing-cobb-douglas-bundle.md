# Unique cost-minimizing Cobb–Douglas bundle

For finitely many inputs, let $A > 0$, exponents $a_i > 0$ with $\sum_i a_i = 1$, input prices $w_i > 0$ and an output level $q > 0$. Write

$$c(w, q) = \frac{q}{A} \prod_i \Bigl(\frac{w_i}{a_i}\Bigr)^{a_i}$$

for the closed-form Cobb–Douglas cost.

**Theorem.** If an input bundle $x \ge 0$ satisfies $A \prod_i x_i^{a_i} \ge q$ and $w \cdot x = c(w, q)$, then

$$x_i = \frac{a_i}{w_i}\, c(w, q) \quad \text{for every } i.$$

So the cost-minimizing bundle is unique, and it spends the share $a_i$ of its cost on input $i$.

**Proof.** Let $z_i = w_i x_i / a_i \ge 0$. Then $\sum_i a_i z_i = w \cdot x$ and

$$\prod_i z_i^{a_i} = \prod_i \Bigl(\frac{w_i}{a_i}\Bigr)^{a_i} \prod_i x_i^{a_i} \ge \prod_i \Bigl(\frac{w_i}{a_i}\Bigr)^{a_i} \frac{q}{A} = c(w, q).$$

By the [weighted AM–GM inequality](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md),

$$c(w, q) \le \prod_i z_i^{a_i} \le \sum_i a_i z_i = w \cdot x = c(w, q),$$

so equality holds throughout. By [equality in the weighted AM–GM inequality](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/equality-in-the-weighted-am-gm-inequality.md), with positive weights, all the $z_i$ are equal, say to $z$. Then $w \cdot x = \sum_i a_i z = z$, so $z = c(w, q)$ and $x_i = a_i z / w_i$. ∎

## Expansion

Statement prerequisites:

- [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)
- [Closed-form Cobb–Douglas cost expression](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas-cost.md)

Proof prerequisites:

- [Weighted AM–GM inequality](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Equality in the weighted AM–GM inequality](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/equality-in-the-weighted-am-gm-inequality.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4 and Appendix A, the Cobb–Douglas cost minimization used in the proofs of Lemma 1 and Lemma 3, pp. 41–42 and 67–74.
