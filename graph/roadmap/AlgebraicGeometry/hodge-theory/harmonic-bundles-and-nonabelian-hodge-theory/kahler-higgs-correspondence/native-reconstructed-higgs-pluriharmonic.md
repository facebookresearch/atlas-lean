# Native reconstructed higgs pluriharmonic

Let $M$ be a complex manifold modelled on $\mathbb{C}^n$, and let $B$ be a smooth complex vector
bundle of rank $r$ on $M$, given by finitely many local frames, with a smooth Hermitian metric $h$
and a holomorphic Higgs field $\theta$ (`HolomorphicHiggsField`): the transition functions of the
frames are holomorphic, and $\theta$ is a holomorphic one-form with values in the endomorphisms of
$B$ such that $\theta \wedge \theta = 0$. Let $D$ be a smooth connection on $B$ equal to the sum of
the Chern connection of $h$, of $\theta$ and of the $h$-adjoint of $\theta$
(`reconstructedConnection`). Then $D$ is pluriharmonic for $h$ (`IsPluriharmonic`): with $\nabla$
the $h$-unitary part of $D$ and $\Theta$ the $(1,0)$-part of the $h$-self-adjoint one-form
$D - \nabla$, the $(0,2)$-part of the curvature of $\nabla$ is zero, the $(1,1)$-part of
$d_\nabla \Theta$ is zero, and $\Theta \wedge \Theta = 0$.
