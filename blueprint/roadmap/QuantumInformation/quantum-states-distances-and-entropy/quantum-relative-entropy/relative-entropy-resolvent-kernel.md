# Resolvent kernel of quantum relative entropy

For positive semidefinite $\rho,\sigma\in M_\iota(\mathbb{C})$ and $t > 0$ define

$$
R_t(\rho,\sigma) = \sup_{X \in M_\iota(\mathbb{C})} \Big( 2\operatorname{Re}\operatorname{Tr}(X^*\rho) - \operatorname{Tr}(X^*\sigma X) - t\,\operatorname{Tr}(X^* X\rho) \Big),
$$

the inverse quadratic form at $\rho$ of the operator $L_\sigma + tR_\rho : X\mapsto \sigma X + tX\rho$ on $M_\iota(\mathbb{C})$ with the Hilbert-Schmidt inner product $\langle A,B\rangle = \operatorname{Tr}A^*B$. The supremum is attained, also for singular $\sigma$. For any orthonormal eigenbases $\rho u_j=\lambda_j u_j$ and $\sigma v_i=\mu_i v_i$, the matrices $E_{ij}=v_i u_j^*$ form a Hilbert-Schmidt orthonormal basis of $M_\iota(\mathbb{C})$ with $(L_\sigma + tR_\rho)(E_{ij}) = d_{ij}E_{ij}$, where $d_{ij}=\mu_i+t\lambda_j$. The coefficient $\operatorname{Tr}(E_{ij}^*\rho)=\lambda_j\langle v_i,u_j\rangle$ vanishes when $d_{ij}=0$, and

$$
R_t(\rho,\sigma) = \sum_j\sum_i \frac{\lambda_j^2\,|\langle u_j,v_i\rangle|^2}{d_{ij}},
$$

with every zero-denominator term read as zero. When $\sigma$ is positive definite, $L_\sigma + tR_\rho$ is invertible, the supremum is attained at $X = (L_\sigma + tR_\rho)^{-1}(\rho)$, and

$$
R_t(\rho,\sigma) = \operatorname{Tr}\,\rho\,(L_\sigma + tR_\rho)^{-1}(\rho).
$$

## Sources

- M. B. Ruskai, "Another short and elementary proof of strong subadditivity of quantum entropy", Reports on Mathematical Physics 60(1):1-12, 2007, Section 2.1 (left and right multiplication), statement (II) of Section 2.2, and Section 2.4, eqs. (16)-(17). These sections give the left and right multiplication operators, the inverse quadratic form and the completion of the square. They do not give the singular-case attainment and double-sum formula in the eigenbasis form stated here.
