# Flip decomposition and the signed limit of the degree pairing

Let $M$ be a loopless matroid of rank $r+1$ on a finite nonempty set $E$. Consider a flip $P_-\to P_+$ with center $Z$ of rank $z\ge2$. Write $A_+=A^*(M,P_+)_{\mathbb R}$, $A_-$ for the image of the old real ring by $\Phi_Z$, and $B=A^*(M/Z)_{\mathbb R}$. Use the filter degrees. In positive degree $q$ the pullback and the Gysin maps $\Psi_Z^{p,q}:B^{q-p}\to A_+^q$ give a direct sum

$$
A_+^q=A_-^q\oplus G^q,\qquad G^q=\bigoplus_{p=1}^{z-1}\operatorname{im}\Psi_Z^{p,q}.
$$

The Gysin map sends a flag monomial to $x_Z^p$ times its lift using flats above $Z$. Negative graded pieces are zero. Put $T=\mathbb R[X]/(X^{z-1})\otimes B$, with product degree normalized by $(-X)^{z-2}\mapsto1$ on the first factor. Write $j:T^{q-1}\to G^q$ for the isomorphism $X^{p-1}\otimes a\mapsto\Psi_Z^{p,q}(a)$.

For $t>0$, let $S_t$ fix $A_-$ and scale the $p$th Gysin summand by $t^{p-z/2}$. For $b_i+j(c_i)$ of complementary degrees $q,r-q$ in $A_+$, with $b_i\in A_-$ and $c_i\in T$, the limiting pairing is

$$
\lim_{t\downarrow0}\deg_+\bigl(S_t(b_1+j(c_1))S_t(b_2+j(c_2))\bigr)
=\deg_-(b_1b_2)-\deg_T(c_1c_2).
$$

## Expansion

Separate the Gysin construction and the direct sum proved simultaneously with duality. For the limit use the vanishing mixed blocks and the complementary Gysin indices. Track the factor $(-1)^{z-1}$ in the top product against the normalization of $T$; the minus sign belongs to the degree pairing, before the Hodge–Riemann sign.

## Depends on

- [Matroidal flip at a maximal missing flat](matroidal-flip.md)
- [Chow ring of a matroid with an order filter](chow-ring-of-an-order-filter.md)
- [Pullback across a matroidal flip](pullback-across-a-matroidal-flip.md)
- [Degree isomorphism for a matroid with an order filter](top-degree-of-an-order-filter.md)

## Proof depends on

None.

## Sources

- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n2-p01-p.pdf), Annals of Mathematics 188 (2018), 381–452, Proposition 6.8(1), pp. 415–416, Proposition 6.17 and Theorem 6.18, pp. 420–421, the identification and degrees on pp. 435–436, and the rescaling and Claim (1) in the proof of Proposition 8.7, pp. 437–438.
