# Kummer surface of a genus-two Jacobian

The Kummer surface $\mathcal{K} = \mathrm{Jac}(C)/\{\pm 1\}$ of a smooth genus-$2$ curve $C$ embeds as a quartic surface in $\mathbb{P}^3$ with $16$ ordinary double points (nodes) corresponding to the $2$-torsion subgroup $\mathrm{Jac}(C)[2]$, supporting $x$-only differential scalar multiplication.

Let $C/k$ be a smooth genus-$2$ curve over a field $k$ of characteristic different from $2$, with Jacobian $J = \mathrm{Jac}(C)$ and negation involution $[-1] : J \to J$. The **Kummer surface** of $C$ is the quotient variety

$$
\mathcal{K} = J / \{\pm 1\}.
$$

The linear system $|2\Theta|$ (where $\Theta \subset J$ is the theta divisor) is base-point-free of dimension $3$ and induces a degree-$2$ morphism $J \to \mathbb{P}^3_k$ factoring through an embedding $\mathcal{K} \hookrightarrow \mathbb{P}^3_k$ as a singular quartic hypersurface with precisely $16$ ordinary double points (the images of $J[2] \cong (\mathbb{Z}/2\mathbb{Z})^4$).

Although $\mathcal{K}$ is not a group, the addition law on $J$ induces well-defined biquadratic forms on $\mathcal{K} \times \mathcal{K}$ that compute the coordinates of $P + Q$ from $P, Q$, and $P - Q$ (**differential addition**), enabling Montgomery-ladder scalar multiplication on $\mathcal{K}$ using projective formulas without field inversions.

## Depends on

- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)
- [Rosenhain normal form for genus-two curves](rosenhain-normal-form-genus-two.md)

## Proof depends on

None.

## Sources

- J. W. S. Cassels and E. V. Flynn, *Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2*, London Mathematical Society Lecture Note Series 230, Cambridge University Press, 1996, [doi:10.1017/CBO9780511526084](https://doi.org/10.1017/CBO9780511526084), Chapter 3.
- P. Gaudry, "Fast genus 2 arithmetic based on theta functions", *Journal of Mathematical Cryptology* **1** (2007), 243–265, [doi:10.1515/JMC.2007.012](https://doi.org/10.1515/JMC.2007.012).
