# Convex-Lipschitz-bounded learning problems

In Euclidean dimension $d$, let $H \subseteq \mathbb{R}^d$ be a hypothesis class, $Z$ a set of examples and
$\ell : H \times Z \to [0,\infty)$ a loss. Write $f_z(w) = \ell(w,z)$ and use the Euclidean norm.
For $\rho,B \ge 0$, the problem $(H,Z,\ell)$ is **convex-Lipschitz-bounded** with parameters
$\rho,B$ if the following hold:

- $H$ is convex and $\|w\| \le B$ for every $w \in H$.
- For each $z \in Z$, the function $f_z$ is convex and $\rho$-Lipschitz on $H$. That is, for
  $u,v \in H$ and $0 \le t \le 1$,

    $$
    f_z((1-t)u+tv) \le (1-t)f_z(u)+tf_z(v), \qquad
    |f_z(u)-f_z(v)| \le \rho\|u-v\|.
    $$

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Related topics

- [Lipschitz maps](../../../../Topology/metric-spaces/lipschitz-maps/README.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), §12.2.2, Definition 12.12 (p. 166); §3.2 (p. 48) for losses and Definitions 12.1, 12.2, 12.6 and 12.10 for convexity and Lipschitz continuity.
