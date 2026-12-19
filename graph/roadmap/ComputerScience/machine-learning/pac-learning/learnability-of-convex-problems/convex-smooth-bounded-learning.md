# Convex-smooth-bounded learning problems

In Euclidean dimension $d$, let $H \subseteq \mathbb{R}^d$ be a hypothesis class and $Z$ a set of examples.
For each $z \in Z$, write $f_z : \mathbb{R}^d \to \mathbb{R}$ for the loss as a function of the parameter, so that
$\ell(w,z) = f_z(w)$ for $w \in H$. Use the Euclidean norm. For $\beta,B \ge 0$, the problem
$(H,Z,\ell)$ is **convex-smooth-bounded** with parameters $\beta,B$ if the following hold:

- $H$ is convex and $\|w\| \le B$ for every $w \in H$.
- For each $z \in Z$, the loss is convex on $H$: for $u,v \in H$ and $0 \le t \le 1$,
  $f_z((1-t)u+tv) \le (1-t)f_z(u)+tf_z(v)$.
- Each $f_z$ is nonnegative and $\beta$-smooth on $\mathbb{R}^d$: it is differentiable and its
  gradient satisfies

    $$
    \|\nabla f_z(u)-\nabla f_z(v)\| \le \beta\|u-v\| \qquad (u,v \in \mathbb{R}^d).
    $$

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Related topics

- [Lipschitz maps](../../../../Topology/metric-spaces/lipschitz-maps/README.md)
- [Convex functions with $1$-Lipschitz gradient](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/is-unit-smooth-convex.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), §12.2.2, Definition 12.13 and the note following it (p. 166); Definitions 12.1, 12.2 and 12.10 for convexity on the hypothesis class, and §12.1.3, Definition 12.8 and equation (12.6) (p. 162) for smoothness and nonnegativity on the ambient space.
