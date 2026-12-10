# One backward step through an augmented layer

Given a physical map
$M : \mathbb{R}^d \to \mathbb{R}^d$, a stage cost $\ell : \mathbb{R}^d \to \mathbb{R}$ and a state
$x$, the backward step sends a cotangent $(\delta, c)$ to
$(DM(x)^{*} \delta + c\,\nabla \ell(x), c)$, where $DM(x)^{*}$ is the adjoint of the derivative of
$M$ at $x$ on the physical space. The derivative $DM(x)$ is taken to be $0$ if $M$ is not
differentiable at $x$, and the gradient $\nabla \ell(x)$ is taken to be $0$ if $\ell$ is not
differentiable at $x$.
