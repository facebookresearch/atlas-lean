# The CFN probability law on a tree

Let $T=(V,E)$ be a finite nonempty tree, with a nonnegative real length $d(e)$ on each edge $e$. Put $p(e)=(1-e^{-2d(e)})/2$. The Cavender–Farris–Neyman (CFN) law of a spin assignment $\sigma\in\{-1,1\}^{V}$ is given, for each $x\in\{-1,1\}^{V}$, by

$$
\Pr(\sigma=x)=\frac12\prod_{e=\{u,v\}\in E}\left((1-p(e))\mathbf{1}_{\{x_u=x_v\}}+p(e)\mathbf{1}_{\{x_u\ne x_v\}}\right),
$$

where $\mathbf{1}_{A}$ is the indicator of $A$ and an empty product is $1$. Equivalently, after choosing any vertex as the root, draw a uniform root spin and copy it down the tree, flipping the parent spin on each edge $e$ with probability $p(e)$ independently of the root spin and the other edge flips. A leaf character is the restriction of one draw to the leaves, indexed by their labels when the leaves are labeled.

## Depends on

- [Cfn Flip Prob](../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/long-branch-attraction-in-species-tree-estimation/cfn-flip-prob.md)

## Proof depends on

None.

## Sources

- C. Daskalakis, E. Mossel and S. Roch, Evolutionary trees and the Ising model on the Bethe lattice: a proof of Steel's conjecture, Probab. Theory Related Fields 149 (2011), 149–189, arXiv:math/0509575v3, Section 1.1 (Markov Model of Evolution) and Section 2 (Ancestral Reconstruction and General Trees).
