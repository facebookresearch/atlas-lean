# The real interval endpoint operator homotopy

The evaluation morphisms C([0,1],R)→R at zero and one become operator homotopic after degenerate addition.

## Proof sketch

Use real L²[0,2pi] with the skew Hilbert transform D(1)=0,D(cos nx)=−sin nx,D(sin nx)=cos nx. For h(0)=1,h(2pi)=−1 and |h|≤1, T_h=M_h−sqrt(I−M_h²)D is essentially unitary. At h=cos(x/2), its real kernel is span(1−cos x) and half-integer Fourier modes show surjectivity, so its real index is one. Choose endpoint plateaus and compactly block-diagonalize at their cutoffs; the complements are exact scalar unitaries. The plateau path and scalar Fredholm normalization give the endpoint homotopy.

## Depends on

- [Zero-degree Kasparov cycles over graded real C*-algebras](../../../../real/real-kasparov-cycle.md)

## Proof depends on

- [Real scalar Fredholm normalization by operator homotopy](../modules-and-cycle-normalization/real-scalar-operator-fredholm-normalization.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Lemma18.5.1 full real-valued Fourier construction, pp.175–177; explicit compact block-diagonalization retains its endpoint claim.
