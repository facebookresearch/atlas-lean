# Response-satisfiability and halfspace oracles

In a Blackwell game $(X,Y,u,S)$, a set $B\subseteq\mathbb R^d$ is **satisfiable**
if some $x\in X$ gives $u(x,y)\in B$ for all $y\in Y$. The target $S$ is
**response-satisfiable** if instead the action may depend on $y$:

$$
\forall y\in Y\;\exists x\in X,\quad u(x,y)\in S.
$$

The target is **halfspace-satisfiable** if every closed halfspace
$H=\{z:\langle\theta,z\rangle\le c\}$ containing $S$ is satisfiable,
where $\theta\in\mathbb R^d$ and $c\in\mathbb R$. A halfspace oracle assigns
an action $O(H)\in X$ to each such $H$. Validity requires
$u(O(H),y)\in H$ for every such $H$ and every $y\in Y$, with no restriction
on the action for $H=\mathbb R^d$ when $\theta=0$ and $c=0$.

## Depends on

- [Blackwell games and approachability of a target](blackwell-game-and-approachability.md)

## Proof depends on

None.

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §2.3, Definition 4 and the oracle definition after Lemma 7, pp. 31-32; Algorithm 2, p. 38, for the homogeneous constraints.
