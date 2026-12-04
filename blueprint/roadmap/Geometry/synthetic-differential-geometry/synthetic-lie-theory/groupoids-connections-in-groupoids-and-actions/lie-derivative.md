# The Lie derivative

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $E\to M$ a vector bundle with KL fibres and an
order-one natural structure. Write $A_f:E_x\to E_y$ for the covariant fibre
transport given by an arrow $f:x\to y$ of $\Pi^{(1)}(M)$.
For a field $X$ and a section 1-jet $s$ at $x$, define $L_Xs\in E_x$ by
$$
d\,L_Xs=A_{j^1_xX_d}^{-1}\bigl(s(X_d(x))\bigr)-s(x)\qquad(d\in D).
$$
The right side vanishes at zero; the KL property of $E_x$ supplies a unique
principal part. The construction depends only on first jets of $X,s$, giving
$L:J^1TM\times_MJ^1E\to E$. For global sections, apply this map to their
prolongations. A linear natural action makes $L$ linear in $s$, and it is
linear in $X$. For $E=TM$ with the tangent natural action, $L_XY=[X,Y]$.
It suffices to act by the near-identity part of the first jet groupoid.

## Depends on

- [Actions of groupoids on bundles](action-of-a-groupoid.md)
- [The jet bundle J^k E](../../jets-and-differential-operators/jets-and-jet-bundles/jet-bundle-of-a-bundle.md)
- [Vector field](../../microlinearity-and-tangent-bundles/vector-fields-and-infinitesimal-transformations/vector-field.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [Lie bracket of vector fields](../../microlinearity-and-tangent-bundles/lie-bracket-of-vector-fields/lie-bracket-of-vector-fields.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.4, (5.4.1), Remark 5.4.1 and Proposition 5.4.2.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
