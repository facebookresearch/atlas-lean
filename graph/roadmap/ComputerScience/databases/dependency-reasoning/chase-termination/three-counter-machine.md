# Three-counter machines with a time counter

Write $\mathbb N=\{0,1,2,\ldots\}$. A three-counter machine is specified by a finite nonempty state set $Q$, an initial state $s_1\in Q$, and a partial function $\delta:Q\times\{0,1\}^2\rightharpoonup Q\times\{-1,0,1\}^2$. It starts at $(s_1,0,0,0)$. In a configuration $(s,v_1,v_2,t)\in Q\times\mathbb N^3$, let $b_i=0$ if $v_i=0$ and $b_i=1$ otherwise, for $i\in\{1,2\}$. If $\delta(s,b_1,b_2)=(s',d_1,d_2)$, the next configuration is $(s',\max(0,v_1+d_1),\max(0,v_2+d_2),t+1)$. If the transition is undefined, there is no next configuration. The machine halts if its run reaches such a configuration after finitely many transitions, possibly zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lucas Larroque and Quentin Manière, “Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This”, Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, doi:10.24963/ijcai.2026/438; arXiv:2605.12349v1, §2.1.
