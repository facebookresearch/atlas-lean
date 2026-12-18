# Recursive majority recovers the CFN root with a depth-uniform advantage

Fix $\theta_0\in(1/\sqrt{2},1]$. There are an integer $\ell\ge1$ and a real $\beta>0$, depending only on $\theta_0$, with the following property. Let $T$ be a finite nonempty tree rooted at $\rho$, in which each vertex has either two children or none. Draw one spin assignment $\sigma$ from the CFN law with $e^{-2d(e)}\ge\theta_0$ for every edge $e$, and observe the spins at the vertices with no children, without additional noise. To estimate $\sigma_\rho$, take the least multiple $H$ of $\ell$ that is at least the maximum number of edges from $\rho$ to a leaf. Extend each leaf by a complete binary tree of zero-length edges so that every resulting leaf is $H$ edges from $\rho$, and give all copies of an original leaf its observed spin. Working upwards in blocks of $\ell$ levels, assign to each vertex at the top of a block the majority of the $2^\ell$ labels at the bottom of that block, using independent fair coins for ties. Let $\widehat\sigma_\rho$ be the resulting root label; if $H=0$, it is the observed spin. For each $s\in\{-1,1\}$,

$$
\Pr(\widehat\sigma_\rho=\sigma_\rho\mid \sigma_\rho=s)\ge\frac{1+\beta}{2}.
$$

## Depends on

- [The CFN probability law on a tree](cfn-tree-law.md)

## Proof depends on

None.

## Sources

- C. Daskalakis, E. Mossel and S. Roch, Evolutionary trees and the Ising model on the Bethe lattice: a proof of Steel's conjecture, Probab. Theory Related Fields 149 (2011), 149–189, arXiv:math/0509575v3, Section 2, General Trees and Proposition 2.3, Eq. (4), using Proposition 2.2.
