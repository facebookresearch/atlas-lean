# Firmly nonexpansive and averaged operators

Let $H$ be a real inner product space, let $D \subseteq H$, and write $I$ for the identity map $x \mapsto x$. An operator $T \colon D \to H$ is firmly nonexpansive if $\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle$ for all $x, y \in D$, and $\alpha$-averaged, for $\alpha \in (0, 1]$, if $T = (1 - \alpha) I + \alpha N$ on $D$ for some nonexpansive operator $N \colon D \to H$, that is, one with $\|Nx - Ny\| \le \|x - y\|$ for all $x, y \in D$. Both classes are described by quadratic inequalities over pairs of points, and the firmly nonexpansive operators are the $\frac{1}{2}$-averaged ones.

The two standard examples live in a real Hilbert space $H$. The [nearest-point projection](../../../../../hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto a nonempty closed convex subset of $H$ is firmly nonexpansive: such a subset is complete, so this is the case of a Hilbert space in the [firm nonexpansiveness of the convex projection](../../../../../hilbert-spaces/hilbert-projection-theorem/convex-projection-firmly-nonexpansive.md), whose inequality is the [equivalent form through the complementary operator](firm-nonexpansiveness-through-the-complementary-operator.md). For a convex differentiable $f \colon H \to \mathbb{R}$ with $L$-Lipschitz gradient, $L > 0$, and a step size $0 < h \le 2/L$, the gradient step $I - h \nabla f$ is $\frac{hL}{2}$-averaged.

- [Firmly nonexpansive operators](firmly-nonexpansive-operators.md)
- [Averaged operators](averaged-operators.md)
- [Firm nonexpansiveness through the complementary operator](firm-nonexpansiveness-through-the-complementary-operator.md)
- [Firm nonexpansiveness through the reflected operator](firm-nonexpansiveness-through-the-reflected-operator.md)
- [Averagedness through a quadratic inequality](averagedness-through-a-quadratic-inequality.md)
- [Clearing denominators in the averagedness inequality](clearing-denominators-in-the-averagedness-inequality.md)
- [Averagedness through a quadratic inequality without denominators](averagedness-through-a-quadratic-inequality-without-denominators.md)
- [Firmly nonexpansive operators are the 1/2-averaged operators](firmly-nonexpansive-iff-half-averaged.md)
- [The 1-averaged operators are the nonexpansive operators](one-averaged-iff-nonexpansive.md)
- [Gradient steps for a smooth convex function are averaged up to step size $2/L$](gradient-steps-are-averaged.md)
