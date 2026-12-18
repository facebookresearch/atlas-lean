# Greenberg-Hastings winding-number theorem for excitable media

In the three-state Greenberg-Hastings automaton for excitable media, a finite pattern with a cycle of nonzero winding number sustains rotating activity, some site firing infinitely often; if every winding number vanishes, each site eventually rests.

Let each site of $\mathbb{Z}^2$ be in state $0$ (rest), $1$ (excited) or $2$ (refractory), updated synchronously: $1\to2$, $2\to0$, and $0\to1$ iff some nearest neighbour is in state $1$. For an edge from $x$ to $y$ let its increment be the representative of $(\mathrm{state}(y)-\mathrm{state}(x))\bmod3$ in $\{-1,0,1\}$, and the winding number of a closed nearest-neighbour path the sum of its increments divided by $3$. Let the initial configuration have finitely many non-rest sites.

**Theorem (Greenberg and Hastings, 1978).** Under the hypotheses above winding numbers of closed paths are integers preserved by the dynamics. If some closed path has nonzero winding number, then some site $x$ satisfies

$$
\#\{t\ge0:\ x\text{ is in state }1\text{ at time }t\}=\infty ;
$$

if every closed path has winding number zero, each site $x$ is at rest for all $t\ge t_0(x)$, although activity may persist globally as outgoing waves.

## Depends on

None.

## Proof depends on

- [Curve Integral circle Path](../../../../Analysis/complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Three-state Greenberg-Hastings automaton on the square lattice: rest, excited and refractory states
2. Edge increments in {-1, 0, 1} modulo three and conservation of cycle winding numbers under the update
3. Persistence of excitation from a nonzero-winding cycle and local eventual rest when every winding number vanishes

## Sources

- [J. M. Greenberg and S. P. Hastings, *Spatial patterns for discrete models of diffusion in excitable media*, SIAM J. Appl. Math. 34 (1978), 515-523](https://doi.org/10.1137/0134040)
