# Donor-edge weight after repeated pulses

Let $t\ge 0$ be an integer and $m\in[0,1]$ a real proportion. In the
[repeated-pulse graph](pulse-graph.md) with these parameters, define

$$
w_t(m)=w\bigl(A_t,(B_0,R)\bigr).
$$

Here $w(X,e)$ is the [lineage weight](weight.md) of the [edge](edge.md) $e$ from
node $X$. The edge in the definition runs from the oldest donor $B_0$ to the root
$R$ in child-to-parent order. The event measured is traversal of that edge by a
lineage from the last recipient $A_t$, not just arrival at $R$.
