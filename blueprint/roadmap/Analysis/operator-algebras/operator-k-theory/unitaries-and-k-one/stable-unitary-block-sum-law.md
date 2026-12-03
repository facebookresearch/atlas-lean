# The stable matrix block-sum law

For invertible x,y over a unital complex C*-algebra C, diag(xy,1) is joined to diag(x,y)
by a finite norm-continuous invertible path. For unitary x,y the path is unitary. For
scalar-one relative matrices the path remains scalar-one. Consequently multiplication
and block sum agree and are commutative on both stable invertible and stable unitary
homotopy classes.

## Proof sketch

Use w_t=diag(x,1)u_t diag(y,1)u_t^* with the scalar two-block rotation u_t of angle
pi*t/2. It starts at diag(xy,1), ends at diag(x,y), and its scalar quotient is u_t
u_t^*=1 in the relative case. The analogous rotation interchanges the blocks; applying
the same path with y=x* gives the inverse. Products, inverses and conjugates of
finite-stage paths also prove that the identity component is a normal subgroup, giving
the quotient group before block-sum commutativity.

## Depends on

- [The unital stable unitary homotopy picture](unital-stable-unitary-homotopy.md)
- [Relative stable unitary groups](relative-stable-unitaries.md)
- [The unital stable invertible homotopy picture](unital-stable-invertible-homotopy.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition 3.4.1 and its explicit proof; Proposition 8.1.3.
