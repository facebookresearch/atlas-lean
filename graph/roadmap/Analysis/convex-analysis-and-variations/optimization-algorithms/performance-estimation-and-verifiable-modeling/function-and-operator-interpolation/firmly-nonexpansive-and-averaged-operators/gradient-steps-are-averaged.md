# Gradient steps for a smooth convex function are averaged up to step size $2/L$

Let $H$ be a real Hilbert space, let $L \ge 0$, and let $f \colon H \to \mathbb{R}$ be convex and Fréchet differentiable with $L$-Lipschitz gradient: $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$. Let $0 < h \le 2/L$, where $2/0$ is read as $0$, so that the hypothesis forces $L > 0$. Then for every $D \subseteq H$ the gradient step

$$
I - h \nabla f \colon x \mapsto x - h \nabla f(x),
$$

restricted to $D$, is [$\frac{hL}{2}$-averaged](averaged-operators.md). In particular, for $D = H$, the operator $I - h \nabla f$ is $\frac{hL}{2}$-averaged. The endpoint $h = 2/L$, for which $\frac{hL}{2} = 1$, is included.

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Definition 4.33, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5), for averaged operators.
- P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive operators", [arXiv:1407.5100v2](https://arxiv.org/abs/1407.5100v2), 2014, Definition 1.1, p. 2, for averaged operators with parameter in $(0, 1)$.
