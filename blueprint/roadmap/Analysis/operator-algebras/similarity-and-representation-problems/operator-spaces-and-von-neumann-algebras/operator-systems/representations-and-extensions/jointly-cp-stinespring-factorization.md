# Stinespring factorization of a C*-system bilinear map

For a unital complex C*-algebra A, an operator system S and a jointly CP bilinear
u:A×S→B(H), there are a Hilbert space K, a unital star representation pi:A→B(K), a UCP
map beta:S→B(K) commuting with pi(A), and a bounded V:H→K such that
u(a,s)=V*pi(a)beta(s)V. No normalization u(1,1)=I is assumed.

## Proof sketch

Dilate u1(a)=u(a,1) minimally by Stinespring, so K is the closed span of pi(a)Vx.
For 0≤s≤c1 define b_s on that dense span by sum_(i,j)⟨x_i,u(a_i* a_j,s)y_j⟩; jointCP
gives0≤b_s≤c b_1, which proves representation-independence and boundedness on the
Stinespring quotient. Riesz gives a positive operator beta(s). Linearity extends beta to
S and beta(1)=I. The identity b_s(pi(a)z,w)=b_s(z,pi(a*)w) gives commutation. Applying
jointCP to the positive Gram matrix and a positive matrix over S, then compressing to
matching indices, proves matrix positivity of beta. Evaluating on Vx,pi(a)Vy gives
u(a,s)=V*pi(a)beta(s)V. If u1=0 the whole bilinear map is zero and K=0 gives the same
statement.

## Depends on

- [Jointly completely positive bilinear maps](../matrix-order-and-positive-maps/jointly-completely-positive-bilinear-map.md)
- [Unital completely positive maps](../matrix-order-and-positive-maps/unital-completely-positive-map.md)
- [Representations of complex C*-algebras](../../../../gns-construction/cstar-representation.md)

## Proof depends on

- [Stinespring dilation theorem](../../../../stinespring-dilation.md)
- [Riesz representation theorem for Hilbert spaces](../../../../../hilbert-spaces/riesz-representation-hilbert.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.7, Stinespring construction and minimal dense span.
- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Tensor products of operator systems, Journal of Functional Analysis 261 (2011), 267–299, DOI 10.1016/j.jfa.2011.03.014; arXiv:0910.2210 0910.2210v3 fixed author version — [checked edition](https://arxiv.org/pdf/0910.2210v3), Theorem 5.8 jointCP universal property and Theorem 6.7 C*-factor comparison.
