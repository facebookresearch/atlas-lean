# A compact real parameter interval admits uniform shifted form-energy control

Let H be a nonzero complex Hilbert space and q_z a type(a) family on the common Q, Hermitian for every real parameter in a neighborhood of a compact real interval J⊂U. There exist c≥0 and C≥0 such that, for all t∈J and u∈Q, E_t(u)=Re q_t[u,u]+c||u||_H²≥||u||_H² and |q_prime(t)[u,u]|≤C E_t(u). The constants depend only on the family and J.

## Proof sketch

At a real a∈J, use the complete reference form norm F_a(u)=q_a[u,u]+(1−gamma_a)||u||_H²≥||u||_H². Choose c_a≥max(1,1−gamma_a). Norm holomorphy on Q_a makes |q_t−q_a|≤epsilon F_a with epsilon≤1/2 near a and bounds q_prime(t) by M_a F_a. Since F_a≤q_a+c_a||u||², the shifted energy q_t+c_a||u||² bounds F_a from below by 1/2, and hence |q_prime(t)[u,u]|≤2M_a(q_t+c_a||u||²). A finite cover of J gives common c and C; increase c by1 to obtain the stated H-coercive lower bound. If J is empty the assertion is vacuous. Positivity permits increasing both constants without reversing an inequality for negative q_t.

## Depends on

- [Holomorphic form families of type(a)](../form-holomorphic-families/holomorphic-form-family-type-a.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)

## Proof depends on

- [A type(a) family is norm-holomorphic on a fixed form space](../form-holomorphic-families/type-a-fixed-form-space-holomorphy.md)
- [Form norms on a common closed domain are equivalent](../form-holomorphic-families/common-form-norm-equivalence.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [checked source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII (4.4)–(4.7), printed pp.395–397; derivative-form estimate (4.54), printed p.407.
