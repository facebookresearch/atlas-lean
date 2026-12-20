# Three-dimensional simulation of normal two-stack machines

Consider a deterministic machine with finitely many control states and two stacks over $\{0,1,2\}$. Each instruction operates on one stack: it pushes a symbol and goes to a specified state, or pops the top symbol and branches on it. A stack is an infinite string with an eventually zero tail, read from the top. A configuration is **normal** if both stacks consist of a finite word over $\{1,2\}$ followed by zeros. A machine is normal if it never pushes zero.

Every normal machine of this form can be simulated by a three-dimensional PCD system. There is a set $Y$ of points in the system in bijection with the normal configurations. For $x,y\in Y$, a trajectory goes from $x$ to $y$ in positive time without visiting $Y$ in between if and only if the configuration at $y$ is the successor of the one at $x$.

For control state $q_i$ and stacks $S_1,S_2$, the construction uses the point $(2i+r(S_1),0,r(S_2))$, where for $S=s_1s_2\ldots$ the code is

$$
r(S)=\sum_{j\ge1}s_j3^{-j}.
$$

## Depends on

- [Rational point reachability for PCD systems](rational-point-reachability-for-pcd-systems.md): use the trajectory convention, allowing the field on a subset of three-space as in the simulation construction.

## Proof depends on

- The reduction to a machine with separated or flat incoming transitions on the designated configurations (Claim 17).
- The three-dimensional simulation of such a machine relative to those configurations (Claim 16).

## Expansion

Give the polyhedral pieces for push and pop on each coordinate, including branch boundaries. Verify that the auxiliary encoding empties one stack before a merge and that decoding restores both stacks. Check the first return to the original control states in both directions. The requirement concerns runs from the designated configurations, not arbitrary starting points inside the connecting regions.

## Sources

- Eugene Asarin, Oded Maler and Amir Pnueli, [*Reachability analysis of dynamical systems having piecewise-constant derivatives*](https://doi.org/10.1016/0304-3975(94)00228-B), *Theoretical Computer Science* 138(1) (1995), 35–65. References follow [Maler’s copy dated November 10, 1994](https://www-verimag.imag.fr/PEOPLE/Oded.Maler/Papers/pcd.pdf): Definition 11, p. 29, for simulation; Definition 12 and the stack code, pp. 30–31; §6.3, pp. 33–37, especially Definition 13, Claims 16–17 and Theorem 18.
