# Positive spanning sets and first-order form closure

For nonnegative integers $n,j$ and vectors $a_1, \dots, a_j \in \mathbb{R}^n$ let $F = [a_1 \cdots a_j] \in \mathbb{R}^{n \times j}$ and let $\operatorname{pos}(a_1, \dots, a_j) = \{\sum_i k_i a_i : k_i \ge 0\}$ be their positive span. Then:

1. **Linear test.** $\operatorname{pos}(a_1, \dots, a_j) = \mathbb{R}^n$ if and only if $\operatorname{rank} F = n$ and $Fk = 0$ for some $k$ with every $k_i > 0$.
2. **Dual test.** $\operatorname{pos}(a_1, \dots, a_j) = \mathbb{R}^n$ if and only if the only $c \in \mathbb{R}^n$ with $a_i^\top c \ge 0$ for every $i$ is $c = 0$.
3. **Counting in positive dimension.** Let $n>0$. If $\operatorname{pos}(a_1, \dots, a_j) = \mathbb{R}^n$ then $j \ge n + 1$, and $n + 1$ vectors suffice: $e_1, \dots, e_n, -(e_1 + \dots + e_n)$.

**Proof.** For part 1, if the positive span is everything then so is the linear span, so $\operatorname{rank} F = n$, and writing $-\sum_i a_i = \sum_i k_i a_i$ with $k_i \ge 0$ gives $F(\mathbf{1} + k) = 0$ with positive coefficients. Conversely, any $v = Fc$ for some $c$ by the rank condition, and $v = F(c + tk)$ with $c + tk \ge 0$ for large $t$. For part 2, if the positive span is everything and $a_i^\top c \ge 0$ for all $i$, then $x^\top c \ge 0$ for every $x$, in particular for $x = -c$, so $c = 0$. If the positive span is a proper subset, it is a closed convex cone (finitely generated cones are closed), and separating a point outside it gives $c \ne 0$ with $x^\top c \ge 0$ on the cone, in particular $a_i^\top c \ge 0$. For part 3, part 1 needs $j \ge n$, and $j = n$ is impossible because then $F$ is invertible and $Fk = 0$ forces $k = 0$; the displayed $n + 1$ vectors satisfy part 1 with $k = \mathbf{1}$.

## Remarks

Lynch and Park apply these vector tests to a rigid body with stationary frictionless point contacts. In their first-order contact model, let $\mathcal F_i$ be the normal wrench at contact $i$ and $\mathcal V$ a twist of the body, expressed in the same frame. With the contact normals oriented as in §12.1.7.1, the feasible twists satisfy $\mathcal F_i^\top\mathcal V\ge 0$ at every contact. **First-order form closure** means that only the zero twist is feasible. Under this kinematic premise, item 2 is the positive-span criterion on the contact wrenches. The wrench space has dimension three for a planar body and six for a spatial body. Thus Theorem 12.6 of Lynch and Park gives necessary lower bounds of four and seven point contacts, respectively. The number alone does not guarantee closure: the contact wrenches must positively span the space.

## Sources

- K. M. Lynch and F. C. Park, [*Modern Robotics: Mechanics, Planning, and Control*, May 2017 author preprint](https://hades.mech.northwestern.edu/images/7/7f/MR.pdf), Cambridge University Press, 2017. See Definition 12.1 and fact 2 (pp. 462–463) for positive spans; §12.1.7.1 (pp. 478–479) for the contact half-spaces and Theorem 12.6; and Eq. (12.14) (p. 480) for the linear feasibility test.
