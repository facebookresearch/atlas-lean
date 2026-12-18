# Handy-Schaefer Z-Vector Theorem

For a non-variational energy whose orbital response obeys linear response equations with a perturbation-independent matrix, one perturbation-independent linear solve gives every first derivative.

Let $U$ be an open subset of $\mathbb{R}^k$ (perturbation parameters $x = (x_1,\dots,x_k)$, for example nuclear coordinates or field strengths), let $\kappa : U \to \mathbb{R}^m$ be differentiable at $x_0 \in U$ (orbital-rotation parameters), and let $F : U \times \mathbb{R}^m \to \mathbb{R}$ be differentiable at $(x_0, \kappa(x_0))$. Define the energy $E(x) = F(x, \kappa(x))$ and the orbital gradient $L = \nabla_\kappa F(x_0, \kappa(x_0)) \in \mathbb{R}^m$, which need not vanish. Suppose there are an invertible real $m \times m$ matrix $A$, independent of the perturbation index $j$, and vectors $B^{(1)},\dots,B^{(k)} \in \mathbb{R}^m$ such that the orbital responses $U^{(j)} = \partial_{x_j} \kappa(x_0)$ satisfy the coupled-perturbed equations

$$
A \, U^{(j)} = B^{(j)} \qquad (j = 1,\dots,k).
$$

**Theorem.** Let $z \in \mathbb{R}^m$ be the unique solution of the Z-vector equation $A^{\mathsf{T}} z = L$. Then for every $j = 1,\dots,k$,

$$
\frac{\partial E}{\partial x_j}(x_0) = \frac{\partial F}{\partial x_j}(x_0, \kappa(x_0)) + z^{\mathsf{T}} B^{(j)} .
$$

In particular, all $k$ first derivatives require one linear solve with $A^{\mathsf{T}}$, whose right-hand side $L$ does not depend on $j$, instead of $k$ solves for the responses $U^{(j)}$.

## Context

In analytic gradients of correlated methods such as MP2, configuration interaction or coupled cluster built on Hartree-Fock orbitals, $A$ is the Hartree-Fock orbital Hessian and the $B^{(j)}$ are the coupled-perturbed right-hand sides. The theorem reduces the cost of a full molecular gradient from one response solve per nuclear coordinate to one solve in total, and it is the origin of relaxed densities and Lagrangian gradient methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

The chain rule gives $\partial_{x_j} E = \partial_{x_j} F + L^{\mathsf{T}} U^{(j)}$, and invertibility of $A$ gives $U^{(j)} = A^{-1} B^{(j)}$. Then $L^{\mathsf{T}} A^{-1} B^{(j)} = (A^{-\mathsf{T}} L)^{\mathsf{T}} B^{(j)} = z^{\mathsf{T}} B^{(j)}$. The equivalent Lagrangian view is that $\mathcal{L}(x, \kappa, z) = F(x,\kappa) + z^{\mathsf{T}} g(x,\kappa)$, with $g$ the orbital stationarity conditions, is stationary in $\kappa$ exactly when $z$ solves the Z-vector equation. A fully rigorous treatment in the chemical setting needs the derivation of the coupled-perturbed Hartree-Fock equations from differentiating the Hartree-Fock stationarity conditions, the invertibility of the orbital Hessian at a nondegenerate solution, and the implicit-function theorem that makes $\kappa$ differentiable.

## Sources

- [N. C. Handy and H. F. Schaefer III, On the evaluation of analytic energy derivatives for correlated wave functions, J. Chem. Phys. 81 (1984) 5031-5033](https://doi.org/10.1063/1.447489)
