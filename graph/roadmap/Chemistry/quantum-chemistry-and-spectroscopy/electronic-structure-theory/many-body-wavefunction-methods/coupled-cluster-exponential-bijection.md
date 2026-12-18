# Exponential Parametrization Theorem of Coupled Cluster

In a finite one-particle basis, every intermediate-normalized $N$-electron state is $e^{T}\Phi_0$ for exactly one cluster operator $T$, and the full coupled-cluster equations are equivalent to the full eigenvalue problem.

Let the one-particle space have finite dimension $M$ with orthonormal spin orbitals, let $1 \le N < M$, and let $\Phi_0$ be the reference determinant occupying spin orbitals $1,\dots,N$, with occupied indices $i_1 < \dots < i_k$ and virtual indices $a_1 < \dots < a_k$. For $1 \le k \le N$ the excitation operators are $X_\mu = a_{a_1}^\dagger \cdots a_{a_k}^\dagger a_{i_k} \cdots a_{i_1}$, and $\Phi_\mu = X_\mu \Phi_0$ are the excited determinants. Let $\mathfrak{t}$ be the complex linear span of all $X_\mu$; its elements $T = \sum_\mu t_\mu X_\mu$ are the cluster operators. Let $\mathcal{A} = \{ \Psi \in \mathcal{H}_N : \langle \Phi_0 | \Psi \rangle = 1 \}$ be the affine set of intermediate-normalized states in the $N$-electron space $\mathcal{H}_N$.

**Theorem.** The operators in $\mathfrak{t}$ commute pairwise, $\mathfrak{t}$ is closed under products, and $T_1 \cdots T_{N+1} = 0$ for all $T_1,\dots,T_{N+1} \in \mathfrak{t}$. The map

$$
\mathfrak{t} \to \mathcal{A}, \qquad T \mapsto e^{T} \Phi_0 = \sum_{r=0}^{N} \frac{T^r}{r!} \Phi_0,
$$

is a bijection. Its inverse sends $\Psi = \Phi_0 + C\Phi_0$, with $C \in \mathfrak{t}$ the unique operator such that $C\Phi_0 = \Psi - \Phi_0$, to $T = \sum_{r=1}^{N} (-1)^{r+1} C^r / r$. Both the map and its inverse are polynomial in the coefficients, so the map is a diffeomorphism of the underlying complex vector spaces. Moreover, for $T \in \mathfrak{t}$ and $E \in \mathbb{C}$, one has $H e^{T}\Phi_0 = E e^{T}\Phi_0$ if and only if

$$
\langle \Phi_0 | e^{-T} H e^{T} | \Phi_0 \rangle = E \quad\text{and}\quad \langle \Phi_\mu | e^{-T} H e^{T} | \Phi_0 \rangle = 0 \ \text{ for every excitation } \mu .
$$

Hence the untruncated coupled-cluster equations have exactly one solution for each eigenvector of $H$ not orthogonal to $\Phi_0$, up to normalization, and full coupled cluster is equivalent to full configuration interaction.

## Context

This is the algebraic foundation of coupled-cluster theory: the exponential ansatz loses no states, and truncations of $\mathfrak{t}$ define the CCSD, CCSDT hierarchy. Rohwedder extended the parametrization to the infinite-dimensional continuous setting on appropriate Sobolev-type amplitude spaces.

## Depends on

None.

## Proof depends on

None.

## Expansion

The excitation operators are products of an even number of mutually anticommuting operators $a_a^\dagger$ and $a_i$, all of which raise excitation rank relative to $\Phi_0$; hence they generate a commutative nilpotent algebra, a product of excitations is either zero or plus or minus another excitation, and any product of $N+1$ of them vanishes because it would have to annihilate more than $N$ distinct occupied orbitals. The map $C \mapsto C\Phi_0$ is a linear bijection from $\mathfrak{t}$ onto the orthogonal complement of $\Phi_0$ because the excited determinants form an orthonormal basis of it. In a commutative nilpotent algebra, exponential and logarithm are mutually inverse polynomial bijections between $\mathfrak{t}$ and $1 + \mathfrak{t}$, giving the bijection; the eigenvalue equivalence follows because $e^{-T}$ is invertible and $\{\Phi_0\} \cup \{\Phi_\mu\}$ is a basis. A fully rigorous proof needs the fermionic Fock space with its determinant basis, the closure and nilpotency lemmas for excitation operators, and exponential-logarithm inversion in commutative nilpotent algebras.

## Sources

- [J. Cizek, On the correlation problem in atomic and molecular systems, J. Chem. Phys. 45 (1966) 4256-4266](https://doi.org/10.1063/1.1727484)
- [T. Rohwedder, The continuous coupled cluster formulation for the electronic Schroedinger equation, ESAIM: M2AN 47 (2013) 421-447](https://doi.org/10.1051/m2an/2012035)
