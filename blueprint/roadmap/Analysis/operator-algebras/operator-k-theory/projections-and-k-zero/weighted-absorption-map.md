# The compact weighted map in Hilbert-module absorption

Let B be unital and E a countably generated complete Hilbert B-module. Choose bounded
generators eta_j, each repeated infinitely often, and standard basis xi_j of H_B. The
map T(xi_j)=2^(−j)eta_j⊕4^(−j)xi_j extends to an adjointable compact operator H_B→E⊕H_B.
It is injective and has dense range, and T*T has dense range.

## Proof sketch

The rank-one series sum_j 2^(−j)theta_(eta_j+2^(−j)xi_j,xi_j) converges in operator norm
and defines T. The second diagonal component proves injectivity. Rescaling the
infinitely repeated generator columns makes eta⊕0 a limit of range vectors, then
recovers each 0⊕xi_j, proving density. With S=diag(4^(−j)), T*T≥S*S and the positive
dense diagonal S*S has dense range; apply positive range domination.

## Depends on

- [H](../../../not-yet-classified/standard/h.md)
- [Is Countably Generated](../../../not-yet-classified/generation/is-countably-generated.md)
- [Rank One](../../../not-yet-classified/compact/rank-one.md)
- [End](../../../not-yet-classified/adjointable/end.md)

## Proof depends on

- [Dense range under positive operator domination](positive-module-range-domination.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 13.6.2 and its full weighted-generator proof, printed p.112.
