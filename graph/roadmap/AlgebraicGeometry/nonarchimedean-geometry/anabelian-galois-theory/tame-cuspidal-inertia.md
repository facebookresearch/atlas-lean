# Recognizing inertia and decomposition groups at tame cusps

Let $U$ and $V$ be smooth geometrically connected affine hyperbolic curves over finite fields.
Use the arithmetic tame fundamental groups $\Pi_U^t,\Pi_V^t$ and the normalizations of their
smooth compactifications in the corresponding tame extensions. Write $B_U,B_V$ for the sets of
points of these normalizations above the respective boundaries. For each such point $z$, write
$D_z$ for its stabilizer and $I_z$ for the kernel of the action of $D_z$ on its residue field.

On either boundary the assignment $z\mapsto I_z$ is injective, and $D_z$ is the normalizer of
$I_z$ in the corresponding arithmetic tame group. Every Frobenius-preserving isomorphism
$\alpha:\Pi_U^t\xrightarrow{\sim}\Pi_V^t$ satisfies

$$
\{\alpha(I_z):z\in B_U\}=\{I_w:w\in B_V\},\qquad
\{\alpha(D_z):z\in B_U\}=\{D_w:w\in B_V\}.
$$

## Depends on

- [Tame fundamental groups, point subgroups and Frobenius](tame-point-subgroups.md)

## Proof depends on

- [Classification of finite étale covers](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Expansion

Separate the distinction of two lifts on a sufficiently large finite cover from recognition of
inertia by Frobenius weights. For the weight argument, distinguish the contribution at infinity
from the Tate module of the compactification's Jacobian. Then recover the stabilizers by
normalizers. Work in the tame quotient, not with wild inertia in the full group.

## Sources

- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §1 with all primes, Proposition 1.8(i) and its proof, Corollary 1.12(ii),
  Definitions 1.13–1.14 and Theorem 1.18(i)–(ii) and its proof.
- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §§2.2 and 2.4, pp. 6–8, for the weight argument in
  characteristic zero; the finite-field application is in the proof of Theorem 1.18 above.
