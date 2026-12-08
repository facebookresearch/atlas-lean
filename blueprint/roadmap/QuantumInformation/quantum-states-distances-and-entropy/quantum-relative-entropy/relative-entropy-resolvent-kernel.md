# Resolvent kernel of quantum relative entropy

For positive semidefinite $\rho,\sigma\in M_\iota(\mathbb{C})$ and $t > 0$ define

$$
R_t(\rho,\sigma) = \sup_{X \in M_\iota(\mathbb{C})} \Big( 2\operatorname{Re}\operatorname{Tr}(X^*\rho) - \operatorname{Tr}(X^*\sigma X) - t\,\operatorname{Tr}(X^* X\rho) \Big),
$$

the inverse quadratic form at $\rho$ of the operator $L_\sigma + tR_\rho : X\mapsto \sigma X + tX\rho$ on $M_\iota(\mathbb{C})$ with the Hilbert-Schmidt inner product $\langle A,B\rangle = \operatorname{Tr}A^*B$. When $\sigma$ is positive definite, $L_\sigma + tR_\rho$ is invertible, the supremum is attained at $X = (L_\sigma + tR_\rho)^{-1}(\rho)$, and

$$
R_t(\rho,\sigma) = \operatorname{Tr}\,\rho\,(L_\sigma + tR_\rho)^{-1}(\rho).
$$

## Sources

- M. B. Ruskai, "Another short and elementary proof of strong subadditivity of quantum entropy", Reports on Mathematical Physics 60(1):1-12, 2007, Section 2.1 (left and right multiplication), statement (II) of Section 2.2, and Section 2.4, eqs. (16)-(17).
