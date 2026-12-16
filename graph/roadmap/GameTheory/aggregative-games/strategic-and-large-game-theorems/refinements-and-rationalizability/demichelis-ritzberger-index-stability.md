# Demichelis-Ritzberger index condition for evolutionary stability

Demichelis and Ritzberger link evolutionary and strategic stability: a component of Nash equilibria that is asymptotically stable under some Nash dynamics must have index equal to its Euler characteristic.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. A Nash field is a family of Lipschitz vector fields $v_G$ on $\Sigma$, depending continuously on the game, under which $\Sigma$ is forward invariant and whose zeros are exactly the Nash equilibria of each game. A compact set $C$ is asymptotically stable for $v_G$ if it is Lyapunov stable and attracts all trajectories starting in some neighborhood. For a component $C$ of $\operatorname{NE}(G)$, $\operatorname{ind}(C)$ is its equilibrium index and $\chi(C)$ its Euler characteristic, well defined because $C$ is a compact semialgebraic set.

**Theorem (Demichelis–Ritzberger 2003).** If a component $C$ of $\operatorname{NE}(G)$ is asymptotically stable under the dynamics of some Nash field, then

$$
\operatorname{ind}(C)=\chi(C).
$$

In particular a contractible component, for which $\chi(C)=1$, that has index $0$ is not asymptotically stable under any Nash field.

## Expansion

- Relate the index of $C$ to the index of the vector field $v_G$ around $C$, using that its zeros are the Nash equilibria and the index does not depend on the Nash field.
- Apply the theorem that an asymptotically stable compact attractor of a flow has a Lyapunov neighborhood whose vector-field index equals the Euler characteristic of the attractor.
- Combine the two equalities; the stated corollary follows since contractible sets have Euler characteristic one.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Demichelis, S., and Ritzberger, K. (2003). From evolutionary to strategic stability. Journal of Economic Theory 113](https://doi.org/10.1016/s0022-0531(03)00078-4)
