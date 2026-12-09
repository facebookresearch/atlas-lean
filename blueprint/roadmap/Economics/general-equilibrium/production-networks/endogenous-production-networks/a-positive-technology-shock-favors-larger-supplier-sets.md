# A positive technology shock favors larger supplier sets

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) and a [positive technology shock](positive-technology-shock.md) from $A$ to $A'$.

**Theorem.** For every industry $i$, every price vector $P \in \mathbb{R}^n_{>0}$ and all supplier sets $S_i \subseteq S'_i$,

$$K_i\bigl(S'_i, A_i(S'_i), P\bigr) \le K_i\bigl(S_i, A_i(S_i), P\bigr) \implies K_i\bigl(S'_i, A'_i(S'_i), P\bigr) \le K_i\bigl(S_i, A'_i(S_i), P\bigr).$$

At fixed prices, if the larger set is weakly cheaper before the shock, it is weakly cheaper after it.

**Proof.** In the lattice $2^N \times \mathcal A_i$ of the definition, let $x = (S'_i, A_i)$ and $y = (S_i, A'_i)$. Because $S_i \subseteq S'_i$ and $A_i \le A'_i$,

$$x \wedge y = (S_i, A_i), \qquad x \vee y = (S'_i, A'_i).$$

The hypothesis reads $k^P_i(x) \le k^P_i(x \wedge y)$. Quasi-submodularity of $k^P_i$ then gives $k^P_i(x \vee y) \le k^P_i(y)$, which is the conclusion. ∎

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Positive technology shock](positive-technology-shock.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.2, Lemma 2, p. 46, and its proof in Appendix A, p. 72, which uses the quasi-submodularity of Definition 3.
