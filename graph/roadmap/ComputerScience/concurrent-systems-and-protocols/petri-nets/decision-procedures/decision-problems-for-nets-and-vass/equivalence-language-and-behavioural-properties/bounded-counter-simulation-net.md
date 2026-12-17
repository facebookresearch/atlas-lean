# The two-counter simulation net

For nonnegative integers $b_0,b_1$, define $N_{\mathrm{sim}}(b_0,b_1)$ to have four pairwise distinct places $p_i,\bar p_i$ and six pairwise distinct transitions $u_i,d_i,z_i$, indexed by $i\in\{0,1\}$. The places and transitions are disjoint, and each transition is its own label. For each $i$, the initial marking assigns zero tokens to $p_i$ and $b_i$ tokens to $\bar p_i$. The transition $u_i$ takes one token from $\bar p_i$ and puts one on $p_i$; $d_i$ takes one token from $p_i$ and puts one on $\bar p_i$. The transition $z_i$ has both an input from and an output to $\bar p_i$ of weight $b_i$. Every arc weight not specified here is zero.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Uli Schlachter, "Bounded Petri Net Synthesis from Modal Transition Systems is Undecidable", 27th International Conference on Concurrency Theory (CONCUR 2016), LIPIcs 59, Article 15 (2016), doi:10.4230/LIPIcs.CONCUR.2016.15; Section 3, opening construction and Figure 1, pp. 15:4–15:5.
