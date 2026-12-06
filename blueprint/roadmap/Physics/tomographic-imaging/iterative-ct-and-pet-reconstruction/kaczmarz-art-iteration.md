# Kaczmarz (ART) row-action iteration

The Kaczmarz method, known in computed tomography as the Algebraic Reconstruction Technique (ART), updates a candidate image sequentially by relaxed orthogonal projection onto each ray-equation hyperplane.

**Definition.** Let $A \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$) be a real matrix whose rows $a_1^\mathsf{T}, \dots, a_m^\mathsf{T} \in \mathbb{R}^{1 \times n}$ are all nonzero ($\|a_i\|_2 > 0$ for every $i = 1, \dots, m$), let $y \in \mathbb{R}^m$, and let $\omega \in (0, 2)$ be a relaxation parameter. Starting from $x^{(0)} \in \mathbb{R}^n$, one full sweep of the **Kaczmarz (ART) iteration** produces $x^{(k+1)} = z^{(m)}$ from $z^{(0)} = x^{(k)}$ via the cyclic row updates

$$z^{(i)} = z^{(i-1)} + \omega\,\frac{y_i - \langle a_i, z^{(i-1)} \rangle}{\|a_i\|_2^2}\,a_i, \qquad i = 1, \dots, m.$$

At $\omega = 1$, each substep is the Euclidean orthogonal projection of $z^{(i-1)}$ onto the affine hyperplane $H_i = \{x \in \mathbb{R}^n : \langle a_i, x \rangle = y_i\}$.

## Depends on

- [Finite CT design linearity](../finite-ct-design-agreement/ct-design-apply.md)

## Proof depends on

None.

## Sources

- S. Kaczmarz, "Approximate solution of systems of linear equations" (translation of 1937 original), *International Journal of Control* 57(6) (1993), 1269–1271, <https://doi.org/10.1080/00207179308934446>.
- G. T. Herman, *Fundamentals of Computerized Tomography: Image Reconstruction from Projections*, 2nd ed., Springer (2009), Chapter 11 (ART row-action recursion), <https://doi.org/10.1007/978-1-84628-723-7>.
- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter V (algebraic reconstruction technique), <https://doi.org/10.1137/1.9780898719284>.
