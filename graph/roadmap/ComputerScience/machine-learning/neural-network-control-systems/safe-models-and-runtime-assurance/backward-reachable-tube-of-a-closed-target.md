# Backward reachable tube of a closed target

Use the differential game with nonanticipative disturbance strategies on $[-T,0]$, $T>0$. Let $g:\mathbb R^n\to\mathbb R$ be bounded and Lipschitz. The target is the closed set $G_0=\{x:g(x)\le 0\}$, which may be empty or the whole space.

For a duration $\tau\in[0,T]$, put $t=-\tau$. The slice of the backward reachable tube at duration $\tau$ is

$$
G(\tau)=\left\{x\in\mathbb R^n:
\exists\gamma\in\Gamma_t\ \forall u\in\mathcal U_t\ \exists s\in[t,0],\quad
X^{u,\gamma[u]}_{x,t}(s)\in G_0\right\}.
$$

This is capture by the disturbance. One strategy must work against every control, but the hitting time can depend on the control. A hit at the initial or final time counts, and there is no requirement after the hit. At duration zero the only time tested is $0$.

## Depends on

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

## Sources

- I. M. Mitchell, A. M. Bayen and C. J. Tomlin, [*A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*](https://www.cs.ubc.ca/~mitchell/Papers/publishedIEEEtac05.pdf), IEEE Transactions on Automatic Control 50 (2005), §II-A, pp. 948–949, Assumption 3 and (2)–(3).
