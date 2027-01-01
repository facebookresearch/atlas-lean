# Mixed steps of a stochastic hybrid system

A stochastic hybrid system has state space $S=L\times\mathbb R^n$ with the discrete and Borel product $\sigma$-algebra. It has finitely many locations $L$, finitely many real variables and finitely many edges labelled by events from a finite alphabet. Each location $\ell$ has an invariant $I_\ell$ and a continuous evolution $\gamma_\ell(v,t)$ for valuations $v\in\mathbb R^n$ and times $t\ge 0$. An edge $e$ from $\ell$ to $j$ has a guard $G_e$ and a reset set $R_e(w)$ at valuation $w$. Invariants, guards and resets are Borel.

At $(\ell,w)$ the edge is enabled if $w\in I_\ell\cap G_e$ and $R_e(w)\cap I_j$ is nonempty. From $s=(\ell,v)$ the allowed delays $D(s)$ are those $t\ge 0$ for which the evolution stays in $I_\ell$ throughout $[0,t]$ and some edge is enabled at $s+t=(\ell,\gamma_\ell(v,t))$. Require $D(s)\ne\varnothing$ for every state.

A mixed step draws a delay from a law $\mu_s$ giving $D(s)$ probability one. At $s+t$ it draws an edge from a law positive exactly on the enabled edges. For the chosen edge $e$ it draws the new valuation from the reset law $\eta_e(w)$ at the post-delay valuation $w$, and goes to the target location $j$.

The kernel formula uses the law on $R_e(w)$ as given. For a legal mixed step, the switch convention also requires the new valuation to lie in $I_j$. Throughout these reachability results use reset laws compatible with that convention: whenever $e$ is enabled at $(\ell,w)$, require $\eta_e(w)(R_e(w)\cap I_j)=1$. This is a condition on the law, not just the existence test for enabling. No conditioning or resampling is implicit. The edge law is needed only where an edge is enabled. The induced transition kernel $K(s,\cdot)$ is the law of that next state. As in the stochastic transition system semantics, $K(\cdot,A)$ is required to be measurable for every measurable $A\subseteq S$.

## Depends on

- [Hybrid automata and their executions](../hybrid-automata-and-their-executions.md): the continuous evolution is specified here by a function rather than by a set of velocities.
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Kernels between measurable spaces](kernels-between-measurable-spaces.md)
- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)

## Proof depends on

None.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §2.1, Definition 2.1, p. 152 (kernel); §3.1, Definition 3.1 and transition conventions, pp. 155–157, Definitions 3.3 and 3.5 and the intervening formula, pp. 157–158 (data and kernel). The support convention above imposes the switch constraint on p. 156 almost surely; Definition 3.3 alone specifies only a law on the reset set.
