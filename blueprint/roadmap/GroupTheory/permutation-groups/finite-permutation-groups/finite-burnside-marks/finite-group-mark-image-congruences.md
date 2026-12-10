# The congruences characterizing integral Burnside marks

For a finite group $G$, let $f\in C(G)$. For each $H\leq G$ write
$W_GH=N_G(H)/H$. Let $\mathcal K_H$ represent the conjugacy classes under
$N_G(H)$ of the subgroups $H\trianglelefteq K\leq N_G(H)$ for which $K/H$
is cyclic. Write $\mu(K/H)$ for the number of generators of $K/H$, equal to
one for the trivial quotient. Then $f$ is in the image of the mark
homomorphism if and only if, for every $H\leq G$,

$$
\sum_{K\in\mathcal K_H}[N_G(H):N_G(H)\cap N_G(K)]\,\mu(K/H)\,f([K]_G)
  \equiv 0\pmod{|W_GH|}.
$$

Here $[K]_G$ is the conjugacy class of $K$ in $G$, used to evaluate $f$;
the indexing conjugacy classes in the sum are taken under $N_G(H)$.

## Proof sketch

For necessity, Schwede's congruences (6.18) apply to the marks of finite
$G$-sets and extend by additivity to virtual $G$-sets.

Conversely, subtract integral combinations of orbit marks in decreasing
order of subgroup size. After the residual function vanishes on all
larger subgroups, only the $K=H$ term of the congruence at $H$ remains.
Its coefficient is one, so the residual value at $H$ is divisible by
$|W_GH|$. Subtract the corresponding integral multiple of $m_G([G/H])$;
its mark at $H$ is $|W_GH|$ and its marks at larger and nonconjugate
equal-size subgroups vanish. All congruences persist under subtraction,
so the descending procedure exhausts the subgroup classes.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Quotient group](../../../group-basics/quotient-group.md)
- [Cyclic subgroup](../../../group-basics/cyclic-subgroup.md)
- [Subgroup index](../../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [The mark lattice and its index](finite-group-mark-lattice-index.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [author's edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf#page=69), equation (6.18) and the description of its integral image, p. 69.
