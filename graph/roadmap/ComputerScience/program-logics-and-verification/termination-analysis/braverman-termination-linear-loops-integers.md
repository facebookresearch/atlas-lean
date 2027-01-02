# Braverman's termination of integer linear loops

Termination of single-path linear loops over the rationals is decidable, and over the integers it is decidable for homogeneous loops, extending Tiwari's decidability result for loops over the reals.

**Theorem (Braverman, 2006).** Consider loops of the form $\mathbf{while} \ (B x > b) \ \mathbf{do} \ x := A x + c$, where $A$ is an $n \times n$ matrix, $B$ an $m \times n$ matrix, and $b, c$ vectors, all with rational entries, with strict or non-strict inequalities in the guard. It is decidable whether such a loop terminates for every initial value $x \in \mathbb Q^n$. It is also decidable whether a homogeneous loop, with $b = 0$ and $c = 0$, terminates for every initial value $x \in \mathbb Z^n$.

## Expansion

Braverman analyses the asymptotic behaviour of the orbit of $x$ via the Jordan normal form. The Jordan blocks of the eigenvalue $0$ matter only in the first $n$ steps; for example, for $A(u, v) = (v, 0)$ the first coordinate of the orbit of $(0, 1)$ is $0, 1, 0, 0, \dots$. For $k \ge n$ each guard component after $k$ steps is a finite sum of terms $k^i \lambda^k$, where $\lambda$ is a nonzero eigenvalue of $A$, or $\lambda = 1$ because of the constants $b$ and $c$, with coefficients that are affine functions of $x$. If all these coefficients vanish at $x$, the guard component is $0$ for all $k \ge n$, so from there on a non-strict guard holds and a strict one fails. Otherwise, among the terms whose coefficient does not vanish at $x$, those with the largest $|\lambda|$, and among them those with the largest $i$, dominate. After division by $k^i |\lambda|^k$ their sum has a lower limit as $k \to \infty$. According to the dominant terms and to the sign of this limit the space of starts is partitioned into finitely many semialgebraic regions. If the limit is positive, the guard component is positive for all large $k$; if it is negative, the guard component is negative for infinitely many $k$. But the limit can also be $0$, because the dominant terms cancel or nearly cancel along a subsequence of the $k$, and then smaller terms count: $1 + (-1)^k + 2^{-k}$ and $1 + (-1)^k - 2^{-k}$ have the same dominant part and opposite signs at odd $k$. Non-strict guards moreover admit the value $0$: with guard $x \ge 0$ and update $x := 0$ the orbit of $0$ never leaves the guard, although no component ever becomes positive. The starts for which the limit is $0$ therefore have to be analysed as well.

Over the rationals it is not enough that some real start does not terminate. In the loop $\mathbf{while} \ (4x + y \ge 1) \ \mathbf{do} \ (x, y) := (-2x + 4y, 4x)$, an example of Braverman, the non-terminating real starts lie on a half-line of irrational slope, and the loop terminates from every rational start. So the density of $\mathbb Q^n$ in $\mathbb R^n$ does not settle the rational case; one has to decide whether the set of potentially non-terminating starts that the analysis singles out contains a rational point. In the presentation of Ben-Amram, Genaim, Ouaknine and Worrell this set is a computable convex semialgebraic set, the loop fails to terminate over $\mathbb Q^n$ if and only if the set contains a rational point, and that is decidable. For homogeneous loops the integer case reduces to the rational one: if $x \in \mathbb Q^n$ is a non-terminating start and $q \ge 1$ is a common denominator of its entries, then $q x \in \mathbb Z^n$ is a non-terminating start too.

Key unstated prerequisites needed before this node is ready for formalization:

- Jordan normal form and asymptotic dominance in linear recurrences $A^k x$
- Decidability of the existence of rational points in the relevant convex semialgebraic sets, and the scaling argument for integer points of homogeneous loops

## Depends on

None.

## Proof depends on

- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Sources

- M. Braverman, "Termination of integer linear programs", in *Computer Aided Verification (CAV 2006)*, Lecture Notes in Computer Science 4144, Springer (2006), 372–385, [doi:10.1007/11817963_34](https://doi.org/10.1007/11817963_34) (main theorems).
- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, "Termination analysis of linear-constraint programs" (2025), [arXiv:2509.06752](https://arxiv.org/abs/2509.06752) (Section 3.1: Example 3.1, taken from Braverman; Proposition 3.2 and Theorem 3.4).
