# Orthogonality of unit generators between the scattering cone and its dual

Let $r\ge 2$ be an integer and $Q\in\mathbb R^{r\times r}$ have columns of Euclidean norm one.
Write $K(Q)$ for their conic hull, $\mathcal C$ for the cone in the sufficiently scattered
condition and $\mathcal C^*$ for its positive dual. Suppose

$$
\mathcal C\subseteq K(Q)\subseteq\mathcal C^*.
$$

Then the columns of $Q$ are orthonormal and each has coordinate sum one:

$$
Q^\top Q=I_r,\qquad Q^\top\mathbf 1=\mathbf 1,
$$

where $I_r$ is the identity matrix and $\mathbf 1\in\mathbb R^r$ has every entry equal to one.

## Depends on

- [The sufficiently scattered condition for a nonnegative matrix](sufficiently-scattered-matrix.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Bipolar theorem for closed convex cones](../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone-polar-cone.md)
- Full dimensionality of $\mathcal C$: it contains a ball around $\mathbf 1$, so $\mathcal C\subseteq K(Q)$ forces the columns of $Q$ to span $\mathbb R^r$ and $Q$ to be invertible, and then $K(Q)^*=K(Q^{-\top})$.
- Reversal of inclusion under duality, $K_1\subseteq K_2\Rightarrow K_2^*\subseteq K_1^*$, with the bipolar theorem for the closed cones $\mathcal C$ and $K(Q)$: $\mathcal C\subseteq K(Q)$ is equivalent to $K(Q^{-\top})\subseteq\mathcal C^*$.

## Sources

- K. Huang, [*Constrained Matrix and Tensor Factorization: Theory, Algorithms, and Applications*](https://conservancy.umn.edu/server/api/core/bitstreams/8d14594b-507c-4856-8b94-1498c67435a3/content), University of Minnesota PhD dissertation (2016), §2.2, Properties 2.2–2.3 and Example 2.1, p. 14 (duality), Lemma 2.1 and (2.3)–(2.6), pp. 14–15 (unit generators).
