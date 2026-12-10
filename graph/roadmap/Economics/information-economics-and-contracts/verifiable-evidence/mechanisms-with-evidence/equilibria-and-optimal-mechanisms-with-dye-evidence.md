# Equilibria and optimal mechanisms with Dye evidence

In [mechanisms with evidence](mechanisms-with-evidence-and-the-game-without-commitment.md) with Dye evidence, with the cutoffs of [cutoffs for Dye evidence](cutoffs-for-dye-evidence.md):

1. under type-independent utility, the auxiliary game for $i$ has an essentially unique equilibrium; it is in pure strategies, every type makes the same claim $s_i^\ast$, and type $t_i$ presents $T_i$ if $t_i \in T_i^0$ or $v_i(t_i) \le v_i^\ast$ and $\{t_i\}$ otherwise;
2. if $T_i^+$, $T_i^-$ and $T_i^0$ are nonempty and $v_i^+ \le v_i^-$, the auxiliary game for $i$ has an essentially unique equilibrium; it is in pure strategies, every type makes the same claim $\hat s_i$, and type $t_i$ presents $T_i$ if $t_i \in T_i^0$, or $t_i \in T_i^+$ and $v_i(t_i) \le v_i^\ast$, or $t_i \in T_i^-$ and $v_i(t_i) \ge v_i^\ast$, and $\{t_i\}$ otherwise; if instead $v_i^+ > v_i^-$, every equilibrium is essentially equivalent to this one or to the one in which positive and negative types make distinct claims $\hat s_i^+ \ne \hat s_i^-$ and $t_i \in T_i^+$ (resp. $T_i^-$) presents $T_i$ exactly when $t_i \in T_i^0$ or $v_i(t_i) \le v_i^+$ (resp. $v_i(t_i) \ge v_i^-$);
3. let $\hat v_i(t_i)$ be the principal's expectation of $v_i$ in the equilibrium of 1 or 2 that separates positive and negative types when $v_i^+ > v_i^-$: $\hat v_i(t_i) = v_i(t_i)$ for types that present $\{t_i\}$ and the relevant cutoff otherwise; and let $\hat p(\cdot \mid t)$ be any $p \in \Delta(A)$ maximizing $\sum_a p(a)[u_0(a) + \sum_i u_i(a, t_i)\hat v_i(t_i)]$. Under type-independent utility, or under simple type dependence with $T_i^+$, $T_i^-$ and $T_i^0$ nonempty for all $i$, some optimal mechanism has $P(\cdot \mid t, M(t)) = \hat p(\cdot \mid t)$ for all $t$.

## Depends on

- [Cutoffs for Dye evidence](cutoffs-for-dye-evidence.md)
- [Mechanisms with evidence and the game without commitment](mechanisms-with-evidence-and-the-game-without-commitment.md)

## Proof depends on

- [Commitment is not needed with simple type dependence](commitment-is-not-needed-with-simple-type-dependence.md)
- [Cutoffs for Dye evidence](cutoffs-for-dye-evidence.md)

## Sources

- E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566, <https://doi.org/10.3982/ECTA14991>: Section 3.1, Theorem 2 (equilibrium part, p. 540), Theorem 3 with the case $v_i^+ > v_i^-$ (p. 542), the definition (1) of $\hat v_i$ (p. 543), and Corollaries 1 (p. 541) and 2 (p. 543), stated through the mechanism outcome $O_P(t)(a) = P(a \mid t, M(t))$ of Section 2.3; the source argues Theorem 2 after its statement, proves Lemma 1 and Theorem 3 in Appendix B (p. 559), and shows the remaining claim of Corollary 2 in Part SC of its Supplemental Material. Items 2 and 3 carry the nonemptiness conditions under which the cutoffs of Lemma 1 are uniquely defined.
