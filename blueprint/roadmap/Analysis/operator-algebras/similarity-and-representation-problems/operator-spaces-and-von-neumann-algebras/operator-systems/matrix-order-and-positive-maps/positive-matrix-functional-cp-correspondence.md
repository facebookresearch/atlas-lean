# Positive matrix functionals and finite-target CP maps

For an abstract operator system S and n≥1, positive complex functionals lambda:M_n(S)→C
correspond to CP maps phi:S→M_n(C) by phi(s)_ij=n lambda(E_ij⊗s), with inverse
lambda(X)=(1/n)sum_(i,j)phi(X_ij)_ij. No claim that a state lambda makes phi unital is
included.

## Proof sketch

The inverse formulas are entrywise. For Y∈M_m(S)_+ and vectors xi_i∈C^n, the quadratic
form of [phi(Y_ij)] is n lambda(alpha*Y alpha), with scalar alpha_ia=(xi_i)_a;
compression compatibility makes it nonnegative. Conversely evaluate a CP matrix
amplification on the vector sum_i e_i⊗e_i to obtain positivity of lambda. The proof uses
only matrix cones, so the read C*-algebra formula extends unchanged to abstract systems.

## Depends on

- [Abstract operator systems](abstract-operator-system.md)
- [Completely positive map between operator systems](../../../../completely-positive-maps/completely-positive-map.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.11 and both explicit formulas, printed p.136.
