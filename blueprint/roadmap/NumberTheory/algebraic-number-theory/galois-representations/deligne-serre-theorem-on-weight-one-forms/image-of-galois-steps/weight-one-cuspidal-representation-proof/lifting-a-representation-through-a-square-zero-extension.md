# Lifting a representation through a square-zero extension

Let $H$ be a finite group, $A$ a commutative ring in which $|H|$ is invertible, $J \subseteq A$ an ideal with $J^2 = 0$, $n \ge 0$, and
$\rho \colon H \to \mathrm{GL}_n(A/J)$ a homomorphism. Then there is a homomorphism $\tilde\rho \colon H \to \mathrm{GL}_n(A)$ whose reduction modulo
$J$ is $\rho$.

Proof. As $J$ is nilpotent, every $\rho(x)$ has a lift $E(x) \in \mathrm{GL}_n(A)$. The matrices
$f(x, y) = E(x) E(y) E(xy)^{-1} - 1$ have entries in $J$. As $J^2 = 0$, the group $H$ acts on the matrices with entries in $J$ by
$x \cdot X = E(x) X E(x)^{-1}$, and computing $E(x) E(y) E(z)$ in two ways gives
$f(x, y) + f(xy, z) = x \cdot f(y, z) + f(x, yz)$. Summing over $z$ and dividing by $|H|$, the average
$F(x) = |H|^{-1} \sum_{y \in H} f(x, y)$ satisfies $f(x, y) = F(x) + x \cdot F(y) - F(xy)$, and then
$\tilde\rho(x) = (1 - F(x)) E(x)$ is a homomorphism lifting $\rho$. This is the vanishing of the second cohomology of $H$ with
coefficients in the matrices with entries in $J$, as $|H|$ is invertible.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("par un argument standard"), which uses the
  lifting this page and the [lifting over a complete ring](lifting-a-representation-over-a-complete-ring.md) give.
