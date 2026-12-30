# Restriction of ample classes to a subfan

Let $V$ be a finite-dimensional real vector space with its usual topology. Let $\Sigma$ be a finite fan of pointed polyhedral cones in $V$: it contains the faces of each of its cones, and the intersection of any two cones is a face of each. A **subfan** $\Delta$ is itself a fan and every cone of $\Delta$ is a cone of $\Sigma$.

For either fan $\Phi$, write $|\Phi|$ for the union of its cones with the subspace topology. Let $P(\Phi)$ be the vector space of continuous real functions on $|\Phi|$ that agree on each cone with a linear functional on $V$, which may depend on the cone. Let $L(\Phi)$ consist of restrictions of single linear functionals on $V$. Set

$$
A^1(\Phi)=P(\Phi)/L(\Phi).
$$

Use the following local test for an **ample** class $[f]\in A^1(\Phi)$. For each cone $\sigma$ in $\Phi$, the class must have a representative vanishing on $\sigma$ and positive at every nonzero point of each ray $\rho$ of $\Phi$ such that

- $\rho\cap\sigma=\{0\}$, and
- some cone of $\Phi$ contains both $\rho$ and $\sigma$.

Here a ray is a one-dimensional cone. The representative may depend on $\sigma$. If there are no such rays, only the vanishing condition remains. Write $K(\Phi)$ for the set of classes passing this test.

For the inclusion $j:|\Delta|\to|\Sigma|$, restriction induces a linear map

$$
j^*:A^1(\Sigma)\longrightarrow A^1(\Delta),\qquad [f]\longmapsto [f\circ j],
\qquad j^*(K(\Sigma))\subseteq K(\Delta).
$$

## Depends on

- [Polyhedral cone](../../polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/polyhedral-cone.md), in coordinates on $V$
- [Pointed polyhedron](../../polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-pointed.md)
- [Bundled continuous maps](../../../Topology/function-spaces/continuous-maps-and-evaluation/bundled-continuous-maps.md), on the two supports

## Proof depends on

- [Precomposition as a continuous linear map](../../../Topology/function-spaces/continuous-maps-and-evaluation/precomposition-as-a-continuous-linear-map.md), applied to the inclusion of supports and real-valued functions

## Expansion

Model the two spaces of functions and their quotients. Construct restriction on representatives, check independence of representatives and verify the local test at each cone of the subfan.

## Sources

The restriction statement is derived here from the definitions above and the linked precomposition map.
