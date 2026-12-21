# Disciplined Convex Programming curvature, sign, and monotonicity attributes

Disciplined Convex Programming (DCP) tracks three finite abstract attributes on every expression—curvature, sign, and coordinatewise monotonicity—finite attribute sets that enable syntactic, decidable convexity verification; curvature and sign are ordered as below, each with a least and a greatest element and a join of any two values.

Let $\mathcal{K}_{\text{curv}} := \{\mathsf{const}, \mathsf{affine}, \mathsf{convex}, \mathsf{concave}, \mathsf{unknown}\}$ be the **curvature partial order** defined by

$$
\mathsf{const} \preceq \mathsf{affine} \preceq \mathsf{convex} \preceq \mathsf{unknown}, \qquad \mathsf{const} \preceq \mathsf{affine} \preceq \mathsf{concave} \preceq \mathsf{unknown},
$$

with $\mathsf{convex} \vee \mathsf{concave} = \mathsf{unknown}$. Let $\mathcal{K}_{\text{sign}} := \{\mathsf{zero}, \mathsf{nonneg}, \mathsf{nonpos}, \mathsf{unknown}\}$ be the **sign partial order** defined by $\mathsf{zero} \preceq \mathsf{nonneg} \preceq \mathsf{unknown}$ and $\mathsf{zero} \preceq \mathsf{nonpos} \preceq \mathsf{unknown}$. For an extended-real atom $\phi \colon \mathbb{R}^k \to \mathbb{R} \cup \{-\infty, +\infty\}$ and each argument $i \in \{1, \dots, k\}$, its **extended monotonicity** lies in $\mathcal{K}_{\text{mono}} := \{\mathsf{nondec}, \mathsf{noninc}, \mathsf{none}\}$:

- $\phi$ is **nondecreasing** ($\mathsf{nondec}$) in argument $i$ if holding all other arguments fixed, $t_1 \le t_2$ implies $\phi(\dots, t_1, \dots) \le \phi(\dots, t_2, \dots)$ on the entire extended real line (including $\pm\infty$ outside the effective domain);
- $\phi$ is **nonincreasing** ($\mathsf{noninc}$) in argument $i$ if $t_1 \le t_2$ implies $\phi(\dots, t_1, \dots) \ge \phi(\dots, t_2, \dots)$ on the entire extended real line.

Sign propagation governs scalar multiplication ($a \cdot e$ flips $\mathsf{convex} \leftrightarrow \mathsf{concave}$ when $a$ has sign $\mathsf{nonpos}$ and preserves curvature when $a$ has sign $\mathsf{nonneg}$, requiring $a$ to have curvature $\mathsf{const}$), and addition takes the curvature join $\vee$ in $\mathcal{K}_{\text{curv}}$.

## Depends on

- [Finite sums of convex functions are convex](../../../convex-functions/convex-on-finset-sum.md)
- [First-order characterization of convexity](../../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/convex-on-iff-forall-add-fderiv-le.md)

## Proof depends on

- [Finite sums of convex functions are convex](../../../convex-functions/convex-on-finset-sum.md)

## Sources

- M. Grant, S. Boyd, and Y. Ye, "Disciplined convex programming," in *Global Optimization: From Theory to Implementation*, Nonconvex Optimization and Its Applications 84:155–210, Springer, 2006, Sections 6 and 7.2, [doi:10.1007/0-387-30528-9_7](https://doi.org/10.1007/0-387-30528-9_7).
- M. C. Grant, *Disciplined Convex Programming*, PhD thesis, Stanford University, 2004, Chapter 3, [Stanford PDF](https://web.stanford.edu/~boyd/papers/pdf/mcg_thesis.pdf).
