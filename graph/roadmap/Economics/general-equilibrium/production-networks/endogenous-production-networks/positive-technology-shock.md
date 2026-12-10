# Positive technology shock

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), a technology of industry $i$ assigns to every supplier set $S_i \subseteq N$ a shifter $A_i(S_i) \in \mathbb{R}^\ell$. Write $\mathcal A_i = (\mathbb{R}^\ell)^{2^N}$ for the set of such technologies, ordered componentwise, and order the subsets of $N$ by inclusion. Then $2^N \times \mathcal A_i$ is a lattice with

$$(S, B) \vee (T, C) = (S \cup T, \max(B, C)), \qquad (S, B) \wedge (T, C) = (S \cap T, \min(B, C)),$$

where $\max$ and $\min$ are taken componentwise.

For a price vector $P$, write $k^P_i(S, B) = K_i(S, B(S), P)$ for $(S, B) \in 2^N \times \mathcal A_i$. The function $k^P_i$ is *quasi-submodular* if, for all $x, y \in 2^N \times \mathcal A_i$,

$$k^P_i(x) \le k^P_i(x \wedge y) \implies k^P_i(x \vee y) \le k^P_i(y), \qquad k^P_i(x) < k^P_i(x \wedge y) \implies k^P_i(x \vee y) < k^P_i(y).$$

A change of technologies from $A = (A_1, \dots, A_n)$ to $A' = (A'_1, \dots, A'_n)$ is a *positive technology shock* if:

1. (higher level) $A' \ge A$, that is, $A'_i(S_i) \ge A_i(S_i)$ componentwise for every $i$ and $S_i$;
2. (quasi-submodularity) for every $i$ and every price vector $P \in \mathbb{R}^n_{>0}$, $k^P_i$ is quasi-submodular.

The function $k^P_i$ is to be minimized. Its quasi-submodularity is the quasi-supermodularity of $-k^P_i$ in the sense of Milgrom and Shannon.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.2, Definition 3 and its footnote 18, p. 46, with the lattice $(S_i, A_i)$ used in the proof of Lemma 2, Appendix A, p. 72.
