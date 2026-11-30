# Lifting a representation of order prime to the residue characteristic over a complete ring

Let $H$ be a finite group, $A$ a commutative ring in which $|H|$ is invertible, $\mathfrak{m} \subseteq A$ an ideal such that $A$ is complete
and separated for the $\mathfrak{m}$-adic topology, $n \ge 0$, and $\rho \colon H \to \mathrm{GL}_n(A/\mathfrak{m})$ a homomorphism. Then there is a
homomorphism $\tilde\rho \colon H \to \mathrm{GL}_n(A)$ whose reduction modulo $\mathfrak{m}$ is $\rho$.

For a place $\lambda$ above a prime $\ell \nmid |H|$ of a number field, this applies to the completion $\widehat{\mathcal{O}}_\lambda$ of the
valuation ring of $\lambda$, with $\mathfrak{m}$ its maximal ideal, in which $|H|$ is a unit.

Proof. For $m \ge 1$ the kernel $\mathfrak{m}^m / \mathfrak{m}^{m+1}$ of $A/\mathfrak{m}^{m+1} \to A/\mathfrak{m}^m$ has square zero, so
[the square-zero case](lifting-a-representation-through-a-square-zero-extension.md) lifts $\rho$ successively to compatible
homomorphisms $\rho_m \colon H \to \mathrm{GL}_n(A/\mathfrak{m}^m)$. By completeness their entries converge to a matrix $\tilde\rho(x)$ for each $x$,
uniquely by separatedness, so $\tilde\rho$ is multiplicative; $\tilde\rho(x)$ is invertible, its inverse being the limit for $x^{-1}$.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Lifting a representation through a square-zero extension](lifting-a-representation-through-a-square-zero-extension.md), for each step from $\mathfrak{m}^m$ to $\mathfrak{m}^{m+1}$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("par un argument standard").
