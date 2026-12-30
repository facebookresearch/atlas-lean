# Evidence game

An evidence game has a finite nonempty set $T$ of types. The agent learns a type $t$ drawn from a prior $p$ with $p_t>0$ for all $t$ and $\sum_{t\in T}p_t=1$. The principal knows the prior but not the type. A type $t$ can send any message in $L(t)\subseteq T$, subject to two conditions:

- (L1) $t\in L(t)$ for every $t$.
- (L2) If $s\in L(t)$ and $r\in L(s)$ then $r\in L(t)$.

A reward $x\in\mathbb R$ gives the agent $x$ and the principal $h_t(x)$, where each $h_t$ is differentiable. For a probability vector $q$ on $T$, put $h_q(x)=\sum_{t\in T}q_t h_t(x)$. Condition (SP) requires every such $h_q$ to be single-peaked: its derivative vanishes at a point $v(q)$, is positive to the left of that point and negative to its right.

Write $v(t)=v(\mathbf 1_t)$, where $\mathbf 1_t$ is the point mass at $t$, and $v(R)=v(p\mid R)$ for the peak under the prior conditioned on a nonempty subset $R\subseteq T$.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Section III, pp. 696–699](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf): types and prior, III.A (payoffs, (SP) and peaks), III.B ((L1) and (L2)).
