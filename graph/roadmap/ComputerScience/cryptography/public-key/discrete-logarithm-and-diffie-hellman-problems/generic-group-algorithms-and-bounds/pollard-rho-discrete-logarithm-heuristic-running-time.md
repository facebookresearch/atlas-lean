# Heuristic square-root running time of Pollard rho for discrete logarithms

Let $g$ have odd prime order $r$, let $h\in\langle g\rangle$, and fix a Pollard-rho walk. Let $D\subseteq\langle g\rangle$ be the set of *distinguished points*, determined by an easily checked property of a group element's binary representation, and put $\theta=|D|/r$. Start walks one after another at $g^{a_0}h^{b_0}$ with $a_0,b_0$ chosen independently and uniformly modulo $r$; run each walk until it reaches $D$ and store the endpoint with its coefficients. Stop when two walks reach the same distinguished point, then recover the discrete logarithm from their coefficient collision when their $h$-coefficients differ.

Assume Galbraith's Heuristic 14.2.15: the walks reach distinguished points in significantly fewer than $\sqrt r$ updates without cycles or wasted walks, and the expected number of sampled group elements before the first collision is $\sqrt{\pi r/2}$. Assume also the conditions stated before the heuristic, including $\theta>\log(r)/\sqrt r$, sufficiently large $r$, a well-distributed distinguished-point property, and a randomly chosen walk with $n_S>\log r$ parts.

Under these heuristic assumptions, collision detection at the next distinguished point adds an expected $2/\theta$ walk updates, so the expected number of walk updates is

$$
\sqrt{\frac{\pi r}{2}}+\frac{2}{\theta}
=\left(\sqrt{\frac\pi2}+o(1)\right)\sqrt r.
$$

The two colliding $h$-coefficients agree with probability $1/r$; otherwise the recovery step succeeds. This is a heuristic running-time statement: the walk itself and collision recovery are deterministic once their inputs and walk parameters are fixed. Galbraith's cost convention counts one group operation for each call to the walk function. It does not separately charge the exponentiations that form fresh starting points or the precomputation of the multipliers $g_j$, and it is not a bit-complexity bound.

## Depends on

- [Pollard rho walks for discrete logarithms](pollard-rho-discrete-logarithm-walk.md)
- [Recovering a discrete logarithm from a Pollard-rho collision](pollard-rho-discrete-logarithm-collision-recovery.md)

## Proof depends on

None.

## Informally uses

- [The exact collision probability](../../../hash-functions/birthday-bound/collision-prob-eq.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 Chapter 14, Definition 14.2.11, Lemma 14.2.14, Heuristic 14.2.15 with the conditions stated before it, and Theorem 14.2.16 with its proof, printed pp. 293–295.
