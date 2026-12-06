# Ding–Lubetzky–Peres cutoff criterion for reversible birth-and-death chains

A sequence of lazy irreducible birth-and-death chains on $\{0, 1, \dots, n\}$ exhibits total-variation cutoff if and only if the Peres product condition $t_{\mathrm{rel}}^{(n)} = o(t_{\mathrm{mix}}^{(n)})$ holds.

For each $n \ge 1$, let $P_n$ be an irreducible lazy birth-and-death chain on $\{0, 1, \dots, n\}$ (with holding probability at least $1/2$ at every state, hence reversible with nonnegative eigenvalues), relaxation time $t_{\mathrm{rel}}^{(n)} = 1/\gamma_n$, and mixing time $t_{\mathrm{mix}}^{(n)} = t_{\mathrm{mix}}^{(n)}(1/4)$. Then the sequence $(P_n)_{n \ge 1}$ exhibits total-variation cutoff if and only if

$$
\lim_{n \to \infty} \frac{t_{\mathrm{mix}}^{(n)}}{t_{\mathrm{rel}}^{(n)}} = \infty.
$$

Moreover, whenever cutoff occurs, the cutoff window has width at most $w_n = O((t_{\mathrm{rel}}^{(n)} t_{\mathrm{mix}}^{(n)})^{1/2})$.

## Depends on

- [Reversibility of stationary birth–death processes](../../birth-death-processes/reversibility-of-birth-death-processes.md)
- [Cutoff window and the Peres product condition for reversible Markov chains](aldous-diaconis-cutoff-window-and-product-condition.md)

## Proof depends on

- [Reversibility of stationary birth–death processes](../../birth-death-processes/reversibility-of-birth-death-processes.md)
- [A Poincaré inequality bounds the mixing time of the lazy chain](../is-mixed-at-of-poincare.md)
- [Cutoff window and the Peres product condition for reversible Markov chains](aldous-diaconis-cutoff-window-and-product-condition.md)

## Sources

- J. Ding, E. Lubetzky, and Y. Peres, *Total variation cutoff in birth-and-death chains*, Probab. Theory Related Fields 146 (2010), 61–85, Theorem 1, [Springer](https://doi.org/10.1007/s00440-008-0185-3).
- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 18, Section 18.3, Theorem 18.6.
