
# There is no mobility across distinct professions in a steady state

In a steady state $(\lambda, c, w, x)$ of the [economy with self-financed training](steady-state-of-an-economy-with-self-financed-training.md), with an equilibrium that realizes it, the set of individuals $i$ for which $x(h_t(i)) \ne x(h_{t+1}(i))$ for some date $t$ has measure zero: no positive measure of dynasties ever moves between distinct professions.

## Depends on

- [Steady state of an economy where parents finance their children's training](steady-state-of-an-economy-with-self-financed-training.md)

## Proof depends on

- [Steady state of an economy where parents finance their children's training](steady-state-of-an-economy-with-self-financed-training.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the dynasty problem at constant prices is shown to have a value function $V$ that depends on the current profession only through its wage, satisfying the Bellman equation, so that each dynasty's choice $h_{t+1}(i)$ maximizes $u(w(h_t(i)) - x(g)) + \delta V(g)$ over $g$ with $x(g) \le w(h_t(i))$; measurability of the individual choice maps in $i$ is part of this (proof obligation);
- *dominated* professions, as defined on [the definition page](steady-state-of-an-economy-with-self-financed-training.md), are shown to be chosen by no one; it then follows from $\lambda_{t+1} = \lambda$ that $\lambda$ puts no mass on them, and that on the remaining professions $w$ is a strictly increasing function of $x$ (proof obligation);
- the conclusion is drawn, as in the source's proof of Proposition 1: by the single-crossing argument around (A.1), richer parents choose weakly costlier training, so a dynasty moving to a costlier profession must be balanced, in a steady state, by dynasties moving the other way, which the single-crossing property rules out except on a null set; a countable union over dates gives the claim (proof obligation).

## Sources
- D. Mookherjee and D. Ray, "Persistent inequality", *Review of Economic Studies* 70(2):369–393, 2003, <https://doi.org/10.1111/1467-937X.00248> (version read: the typeset journal article): Section 3.1, Proposition 1, and its proof in the Appendix.
