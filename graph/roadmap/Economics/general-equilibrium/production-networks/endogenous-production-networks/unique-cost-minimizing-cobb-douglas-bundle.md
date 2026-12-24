# Unique cost-minimizing Cobb–Douglas bundle

For finitely many inputs, let $A > 0$, exponents $a_i > 0$ with $\sum_i a_i = 1$, input prices $w_i > 0$ and an output level $q \in \mathbb{R}$. Write

$$c(w, q) = \frac{q}{A} \prod_i \Bigl(\frac{w_i}{a_i}\Bigr)^{a_i}$$

for the closed-form Cobb–Douglas cost.

**Theorem.** If an input bundle $x \ge 0$ satisfies $A \prod_i x_i^{a_i} \ge q$ and $w \cdot x = c(w, q)$, then

$$x_i = \frac{a_i}{w_i}\, c(w, q) \quad \text{for every } i.$$

So the cost-minimizing bundle is unique, and it spends the share $a_i$ of its cost on input $i$.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4 and Appendix A, the Cobb–Douglas cost minimization used in the proofs of Lemma 1 and Lemma 3, pp. 41–42 and 67–74.
