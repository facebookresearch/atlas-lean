# Serre fibrations

A map $p:E\to B$ is a Serre fibration if it has the homotopy lifting
property for each closed disk $D^n$, $n\geq 0$. Explicitly, given maps
$g:D^n\to E$ and $h:D^n\times I\to B$ with $p g=h(-,0)$, there is
$\widetilde h:D^n\times I\to E$ with $\widetilde h(-,0)=g$ and
$p\widetilde h=h$. The case $n=0$ gives path lifting.

This formulation tests disks; it does not require that $p$ be a locally
trivial bundle or that it lift homotopies from every space.

## Expansion

Statement prerequisites:

- [Continuous maps](../../topological-spaces/continuous-map.md): the maps to be lifted and their lifts are continuous.
- [The product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): it gives the topology on the disk cylinder.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §4.2, “Fiber Bundles,” Theorem 4.41 and the discussion immediately before its proof on the disk lifting property.
