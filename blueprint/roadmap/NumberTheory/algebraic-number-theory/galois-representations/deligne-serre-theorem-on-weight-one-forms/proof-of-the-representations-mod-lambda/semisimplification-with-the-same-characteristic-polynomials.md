# Semisimplification with the same characteristic polynomials

Let $\Phi$ be a group, $k$ a field and $\rho \colon \Phi \to \mathrm{GL}(V)$ a representation of $\Phi$ on a
finite-dimensional $k$-vector space $V$. Then there are a finite-dimensional $k$-vector space $W$ with $\dim W = \dim V$
and a semisimple representation $\varphi \colon \Phi \to \mathrm{GL}(W)$ such that

$$\det(T - \varphi(s)) = \det(T - \rho(s)) \qquad \text{for every } s \in \Phi.$$

Proof. By induction on $\dim V$, by the standard Jordan–Hölder argument. If $V$ is $0$ or has no $\Phi$-stable subspace
other than $0$ and $V$, take $W = V$ and $\varphi = \rho$. Otherwise let $U$ be a $\Phi$-stable subspace with $0 \ne U
\ne V$; by induction $U$ and $V/U$ have semisimple representations $\varphi_1$ on $W_1$ and $\varphi_2$ on $W_2$ with
the same characteristic polynomials and dimensions, and $\varphi = \varphi_1 \oplus \varphi_2$ on $W_1 \oplus W_2$ is
semisimple. In a basis of $V$ extending one of $U$, each $\rho(s)$ is block upper triangular with diagonal blocks the
matrices of $\rho(s)$ on $U$ and on $V/U$, so $\det(T - \rho(s))$ is the product of their characteristic polynomials,
which is $\det(T - \varphi(s))$. The representation $\varphi$ is the direct sum of the composition factors of $V$, its
semisimplification.

Deligne and Serre use it for the reduction $\tilde\rho_\lambda$ of the $\lambda$-adic representation in §6.12: "Soit
$\varphi$ la semi-simplifiée de $\tilde\rho_\lambda$".

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.12, p. 523.
