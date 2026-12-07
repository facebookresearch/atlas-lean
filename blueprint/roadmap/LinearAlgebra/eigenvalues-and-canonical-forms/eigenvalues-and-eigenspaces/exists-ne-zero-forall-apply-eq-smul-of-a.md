# A character of a commutative algebra of endomorphisms has a joint eigenvector

Let $K$
be a field, $V$ a finite-dimensional $K$-vector space, $A$ a commutative $K$-subalgebra of
$\operatorname{End}_K(V)$ (`IsMulCommutative A`), and $\chi \colon A \to K$ a homomorphism of
$K$-algebras. Then there is a nonzero $v \in V$ with

$$a\, v = \chi(a)\, v \qquad \text{for every } a \in A.$$

This is `Module.exists_ne_zero_forall_smul_eq_algHom` for the faithful action of $A$ on $V$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, proof of Lemme 6.11, p. 522, where $A$ is the image of $K \otimes_{\mathcal{O}} \mathcal{H}$ in $\operatorname{End}_K(K \otimes_{\mathcal{O}} M)$.
