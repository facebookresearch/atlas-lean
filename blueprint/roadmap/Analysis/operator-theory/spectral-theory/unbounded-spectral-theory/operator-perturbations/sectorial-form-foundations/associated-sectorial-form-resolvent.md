# The form-space formula for an associated resolvent

On a nonzero complex Hilbert space H, let T be associated with t. Equip Q with any Hilbert norm equivalent to an associated form norm and write j:Q→H for the inclusion. Let B_lambda represent t-lambda⟨,⟩ on this fixed Q. Whenever B_lambda is invertible, (lambda-T)^-1=-j B_lambda^-1j*. Conversely B_lambda is invertible for every lambda in rho(T), with the same formula.

## Proof sketch

The representation domain criterion proves the formula on any such fixed Q when B_lambda is invertible. At lambda0=gamma-1 the form operator B0 is coercive: equivalence with the associated form norm gives a positive lower constant on the chosen Q norm. Write B_lambda=B0-(lambda-lambda0)j*j and R0=(T-lambda0)^-1=jB0^-1j*. If lambda is in rho(T), I-(lambda-lambda0)R0 is invertible. The identity (I-tUV)^-1=I+tU(I-tVU)^-1V for U=B0^-1j*, V=j yields B_lambda^-1, proving the converse on the whole resolvent.

## Depends on

- [Representation of a closed sectorial form](closed-sectorial-form-representation.md)

## Proof depends on

- [Right-operator representation of a bounded sesquilinear form](bounded-form-right-operator-representation.md)
- [The first resolvent identity for a closed operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/first-closed-operator-resolvent-identity.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI (2.3)–(2.5), printed pp. 323–324; VII (4.5)–(4.6), printed p. 396; explicit inverse-factorization extension.
