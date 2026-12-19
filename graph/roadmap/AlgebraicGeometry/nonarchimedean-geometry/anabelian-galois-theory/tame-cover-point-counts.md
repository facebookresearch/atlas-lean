# Frobenius and point counts on finite tame covers

Let $U/k$ and $V/l$ be smooth geometrically connected affine hyperbolic curves over finite
fields. Let $\alpha:\Pi_U^t\xrightarrow{\sim}\Pi_V^t$ be an isomorphism of their arithmetic
tame fundamental groups as profinite groups. It takes the geometric kernel onto the geometric
kernel and sends the $|k|$-power Frobenius to the $|l|$-power Frobenius on the quotients.

For each open subgroup $H\subseteq\Pi_U^t$, let $U_H$ be the corresponding connected cover
and $k_H$ the fixed field in $\bar k$ of the image of $H$ in $G_k=\operatorname{Gal}(\bar k/k)$.
Use the same notation for subgroups of $\Pi_V^t$. Then

$$
|U_H(k_H)|=|V_{\alpha(H)}(l_{\alpha(H)})|.
$$

The count is over the constant field of each cover, not necessarily over the original field.

## Depends on

- [Tame fundamental groups and the Frobenius convention](tame-point-subgroups.md)
- [Finite étale covers and continuous actions](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Proof depends on

- [The homotopy exact sequence](homotopy-exact-sequence-for-etale-fundamental-group.md)

## Expansion

Separate the recovery of the geometric kernel from the determinant argument that singles out
Frobenius. Then identify the group of each cover with its open subgroup and track the Frobenius
on its constant field. For the count, separate the compactly supported Lefschetz trace
formula for the open curve, duality and the comparison with cohomology of the geometric tame
group at a prime different from the characteristic.

## Sources

- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §1 with all primes, Definitions 1.13–1.14, Proposition 1.15(i), (vii)
  (the open-curve calculation on p. 152) and (viii), Definition 1.16 and Corollary 1.17.
- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §3.1, step (i), and the opening of §3.2, pp. 10–11,
  for the point count by the trace formula and its use with tame covers.
