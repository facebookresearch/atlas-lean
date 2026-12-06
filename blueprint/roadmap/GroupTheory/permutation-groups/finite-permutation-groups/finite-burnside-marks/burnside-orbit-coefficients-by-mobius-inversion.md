# Möbius inversion of Burnside orbit coefficients

Let $G$ be finite and let $f\in C(G)$. Write $f(K)$ for $f([K])$ and use
the Möbius function $\mu$ of the finite poset of **all** subgroups of $G$,
not the poset of conjugacy classes. The coefficient of $[G/H]$ in the
unique rational orbit expansion with marks $f$ is

$$
c_{[H]}=\frac{1}{|N_G(H)/H|}\sum_{H\leq K\leq G}\mu(H,K)f(K).
$$

In particular $f$ is the mark of an integral virtual $G$-set if and only
if the numerator is divisible by $|N_G(H)/H|$ at every $H$. For an actual
action with marks $f$, the numerator counts the points whose stabilizer is
exactly $H$ (not merely conjugate to $H$).

## Proof sketch

Let $b(H)$ count points with stabilizer exactly $H$. Then $f(H)$ sums
$b(K)$ over $K\geq H$. The triangular matrix $\zeta(H,K)=1$ for $H\leq K$
and $0$ otherwise has inverse $\mu$, so inversion on the subgroup poset
gives the numerator in the statement. This argument uses signed counts
for a virtual set and extends rationally. An orbit $G/J$ contributes
no exact-$H$ points unless $J$ is conjugate to $H$. In the orbit $G/H$
those points are the cosets in $N_G(H)/H$. Dividing thus gives the orbit
coefficient. A unique rational orbit expansion exists because the mark
matrix has nonzero determinant; it is integral exactly when each of its
orbit coefficients is integral.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [The mark lattice and its index](finite-group-mark-lattice-index.md)

## Proof depends on

- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)

## Sources

- Serge Bouc, *Burnside rings*, in *Handbook of Algebra*, vol. 2 (2000) — [author copy](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf), Lemma 2.3.1 and the orbit-mark matrix in Theorem 2.3.2, author pp. 3–4; §3.2 and Theorem 3.3.5, author pp. 6–10, for the subgroup-poset inversion underlying the inverse table of marks.
