# Left multiplication is bounded for the CP tensor seminorm

For a unital complex C*-algebra A and the CP tensor form, L_a(b tensor x)=ab tensor x satisfies⟨L_a z,L_a z⟩_Phi≤||a||²⟨z,z⟩_Phi and |L_a z|_Phi≤||a||||z|_Phi. It preserves N_Phi and obeys⟨L_a z,w⟩_Phi=⟨z,L_(a*)w⟩_Phi.

## Proof sketch

The element c=||a||²1−a*a is positive. For z=sum b_i tensor x_i, the matrix[b_i*c b_j] is the Gram matrix of c^(1/2)b_i. Its CP module quadratic value is||a||²⟨z,z⟩−⟨L_a z,L_a z⟩, hence positive. Monotonicity of the positive norm proves the bound and radical invariance. The adjoint pairing identity follows from(ab_i)*=b_i*a*. These are pre-quotient computations, so they do not assume the completed representation already exists.

## Depends on

- [The tensor form induced by a completely positive map](../cp-induced-module-tensor-form.md)

## Proof depends on

- [A CP finite Gram matrix has nonnegative module quadratic value](cp-gram-vector-positivity.md)
- [Continuous functional calculus for a normal element](../../operator-k-theory/cstar-algebra-structure/functional-calculus/continuous-functional-calculus.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.7.2(b), left action in the CP form construction.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.3.1.2 positivity and square roots.
