# The congruences characterizing integral Burnside marks

For a finite group $G$, let $f\in C(G)$. For each $H\leq G$ write
$W_GH=N_G(H)/H$. Then $f$ is in the image of the mark homomorphism if and
only if, for every $H\leq G$,

$$
\sum_{\bar g\in W_GH} f([\langle H,g\rangle])\equiv 0
  \pmod{|W_GH|}.
$$

Here $g$ is any lift of $\bar g$; the subgroup is the inverse image of
the cyclic subgroup $\langle\bar g\rangle$ in $N_G(H)$. When grouping terms
by $N_G(H)$-conjugacy classes of such subgroups $K$, the multiplier of
$f([K])$ is $[N_G(H):N_G(H)\cap N_G(K)]$ times the number of generators of
$K/H$, including one generator for the trivial group.

## Proof sketch

The Weyl group acts on $X^H$, since $N_G(H)$ preserves this set and $H$
acts trivially. For a finite $G$-set $X$, the fixed points of $\bar g$ in
$X^H$ are $X^{\langle H,g\rangle}$. Summing their counts over $\bar g$
counts pairs consisting of a point and an element of its stabilizer.
Each orbit of $W_GH$ contributes $|W_GH|$, by the orbit–stabilizer formula.
This proves the congruence on actual and virtual $G$-sets. The grouped
multiplier counts the conjugates of $K$ under $N_G(H)$ and the generators
of $K/H$ in each corresponding cyclic subgroup.

Conversely, subtract integral combinations of orbit marks in decreasing
order of subgroup size. After the residual function vanishes on all
larger subgroups, the congruence for $H$ has only the identity coset term
remaining: every other coset generates a proper enlargement of $H$.
Hence the residual value at $H$ is divisible by $|W_GH|$. Subtract the
corresponding integral multiple of $m_G([G/H])$; its mark at $H$ is
$|W_GH|$ and its marks at larger and nonconjugate equal-size subgroups
vanish. All congruences persist under subtraction, so the descending
procedure exhausts the subgroup classes.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Quotient group](../../../group-basics/quotient-group.md)
- [Cyclic subgroup](../../../group-basics/cyclic-subgroup.md)
- [Subgroup index](../../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [The mark lattice and its index](finite-group-mark-lattice-index.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Number of conjugates of a subgroup](../../../conjugacy-classes/conjugation-and-the-class-equation/number-of-conjugates-of-a-subgroup.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), equation (6.18) and the description of its integral image, p. 69; the cyclic-subgroup weights there are expressed here as a sum over Weyl elements.
