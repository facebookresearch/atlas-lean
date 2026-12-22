# The successor chain from a single End fact

Fix a three-counter machine $\mathcal M$, a listing of its states with the initial state first, and a multiplier table satisfying the conditions for the simulation rule set $\mathcal R_{\mathcal M}$. Start from the single fact $\mathsf{End}(w)$, where $w$ is a constant. Fix a variant $X$ from the oblivious, semi-oblivious, restricted, and equivalent chases.

A trigger $t=(R,\pi)$ on an atom set $J$ consists of a rule $R$ and a homomorphism $\pi$ from its body into $J$. A homomorphism replaces variables by terms, fixes constants, and sends every source atom to a target atom. The output $O_t$ is obtained by applying $\pi$ to the head and replacing each existential variable by a witness variable. Assign a distinct witness variable to each pair of trigger and existential variable, disjoint from the initial terms, and use the same name for that pair throughout the derivation. Applying a trigger replaces $J$ by $J\cup O_t$.

A trigger is oblivious-applicable if $O_t\not\subseteq J$. It is semi-oblivious-applicable if no trigger for the same rule that agrees with $\pi$ on all variables shared by the body and head has its output contained in $J$. It is restricted-applicable if there is no homomorphism $J\cup O_t\to J$ fixing every term of $J$, and equivalent-applicable if there is no homomorphism $J\cup O_t\to J$ at all.

Take $J_0,J_1,\ldots$ as stages of one cumulative $X$-derivation. Obtain $J_0$ by applying $X$-applicable triggers of rules without existential quantifiers until none remain. For each $n\ge 0$, continue from $J_n$ by exhausting the $X$-applicable triggers of the sole existential rule and then exhausting those of the rules without existential quantifiers, obtaining $J_{n+1}$. In particular, a fired oblivious trigger cannot fire again, since its fixed output remains present.

If $n\ge 1$ and $J_n\ne J_{n-1}$, the terms occurring in $J_n$ can be listed as $u_0,u_1,\ldots,u_n$, all distinct, with $u_0=w$. The atoms of $J_n$ with predicate $S_0$ are exactly

$$
\{S_0(u_{i+1},u_i)\mid 0\le i<n\}.
$$

## Depends on

- [Existential rules for the three-counter simulation](three-counter-chase-rules.md)
- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)

## Proof depends on

None.

## Sources

- Lucas Larroque and Quentin Manière, “Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This”, Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, doi:10.24963/ijcai.2026/438; arXiv:2605.12349v1, Definitions 3–5, §4 for the stage convention, and §4.1 and Appendix A, Lemma 12.
