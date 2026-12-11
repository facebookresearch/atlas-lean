# Support bound for convolution of a distribution with a test function

Let $T$ be a distribution on $\mathbb R^n$, and let $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$. Using closed supports,

$$
 \operatorname{supp}(T*\varphi)\subseteq \{a+b:a\in\operatorname{supp}T,\ b\in\operatorname{supp}\varphi\}.
$$

The support of a function is the closure of the set on which it is nonzero. The support of $T$ is the complement of the largest open set on which it annihilates every test supported there.

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Support of an affine test-function pullback](../test-function-pullbacks/tsupport-affine-precomp-clm.md): the support of $y\mapsto\varphi(x-y)$ is $x-\operatorname{supp}\varphi$.

## Expansion

Attach closedness of the sum of the closed distributional support and the compact kernel support in the last step of Driver’s proof of Theorem 35.3, p. 765.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=777), UC San Diego lecture notes, June 9, 2003, §35.1, Theorem 35.3, case 2, p. 763, and support argument on p. 765; §34.4, Definitions 34.36 and 34.38, p. 740.
