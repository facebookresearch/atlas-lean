# Farkas–Minkowski–Weyl theorem for cones

A cone in $\mathbb{R}^n$ is finitely generated if and only if it is polyhedral, that is, the intersection of finitely many closed linear halfspaces; moreover, rational generators correspond to rational defining inequalities.

Let $n \ge 0$ and let $C \subseteq \mathbb{R}^n$. The following two statements are equivalent:

1. (**V-representation**) There exists a finite set $R \subseteq \mathbb{R}^n$ such that $C = \operatorname{cone}(R)$.
2. (**H-representation**) There exist $m \ge 0$ and $A \in \mathbb{R}^{m \times n}$ such that

$$
C = \{ x \in \mathbb{R}^n : A x \le 0 \}.
$$

Furthermore, $C = \operatorname{cone}(R)$ for some finite $R \subseteq \mathbb{Q}^n$ if and only if $C = \{ x \in \mathbb{R}^n : A x \le 0 \}$ for some $m \ge 0$ and $A \in \mathbb{Q}^{m \times n}$.

## Proof idea

For (1) $\Rightarrow$ (2) (Weyl's theorem), write $C$ as the projection of $\{(x, \lambda) : \lambda \ge 0,\; x = \sum_{r \in R} \lambda_r r\}$ onto $\mathbb{R}^n$, of a polyhedral cone in $\mathbb{R}^n \times \mathbb{R}^R$ and apply Fourier–Motzkin elimination $|R|$ times. For (2) $\Rightarrow$ (1) (Minkowski's theorem), apply the forward direction to the polar cone $C^* = \operatorname{cone}(A^\top) = \{ y : B y \le 0 \}$, and use Farkas' lemma (bipolarity for finitely generated cones) to conclude that $C = (C^*)^* = \operatorname{cone}(B^\top)$. Both directions preserve rationality because Fourier–Motzkin elimination uses only rational arithmetic.

## Depends on

- [Finitely generated cone](polyhedra-and-cones-basic-definitions/fg-cone.md)
- [Polyhedral cone](polyhedra-and-cones-basic-definitions/polyhedral-cone.md)

## Proof depends on

- [Finitely generated cone](polyhedra-and-cones-basic-definitions/fg-cone.md)
- [Polyhedral cone](polyhedra-and-cones-basic-definitions/polyhedral-cone.md)
- [Fourier–Motzkin elimination](fourier-motzkin-elimination.md)
- [Farkas' lemma](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/exists-nonneg-mul-vec-le-iff.md)
- [Finitely generated cones are closed](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/is-closed-hull-finset.md)

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 7 (§7.2), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Lecture 1 (§1.3), <https://doi.org/10.1007/978-1-4613-8431-1>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 3, <https://doi.org/10.1007/978-3-319-11008-0>
