# Ampleness is preserved on a subfan

Let $\Sigma$ be a finite fan of pointed polyhedral cones in a finite-dimensional real vector
space $V$ with its usual topology, and let $\Delta$ be a subfan. For either fan $\Phi$,
write $A^1(\Phi)$ for the space of continuous piecewise linear functions on its support
modulo restrictions of linear functionals on $V$.

A class in $A^1(\Phi)$ is **ample** if for every cone $\sigma$ of $\Phi$ there is a
representative that vanishes on $\sigma$ and is strictly positive at every nonzero point
of each ray $\rho$ of $\Phi$ satisfying both conditions:

- $\rho\cap\sigma=\{0\}$.
- There is a cone of $\Phi$ containing both $\rho$ and $\sigma$.

A ray is a one-dimensional cone. The representative may depend on $\sigma$, but must work
for all the indicated rays at once. If there are none, only vanishing on $\sigma$ is
required. If the fan has no cones, the test is vacuous.

Write $K(\Phi)$ for the set of ample classes. For the inclusion of supports
$j:|\Delta|\to|\Sigma|$, the linear restriction map $j^*:[f]\mapsto[f\circ j]$ satisfies

$$
j^*(K(\Sigma))\subseteq K(\Delta).
$$

## Depends on

- [Piecewise linear functions on a fan](piecewise-linear-functions-on-a-fan.md), for representatives of a class.
- [Restriction of degree-one classes to a subfan](degree-one-classes-on-a-subfan.md), for $j^*$.

## Proof depends on

- [Restricting piecewise linear functions to a subfan](restricting-functions-to-a-subfan.md), applied to a representative chosen for one cone.

## Sources

Preservation of ampleness is derived here from the local test and the restriction formula.
