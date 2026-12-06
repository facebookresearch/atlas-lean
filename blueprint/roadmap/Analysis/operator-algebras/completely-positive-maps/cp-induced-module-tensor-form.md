# The tensor form induced by a completely positive map

Let A be a unital complex C*-algebra, B a possibly nonunital complex C*-algebra, E a complete norm-compatible right Hilbert B-module, and Phi:A→L_B(E) completely positive and complex-linear. On T=A tensor_C E, define⟨a tensor x,b tensor y⟩_Phi=⟨x,Phi(a*b)y⟩_B and extend sesquilinearly. This is well defined, right-action compatible, Hermitian and positive semidefinite, with⟨sum a_i tensor x_i,sum a_i tensor x_i⟩=sum_ij⟨x_i,Phi(a_i*a_j)x_j⟩≥0.

## Construction

The scalar tensor relations give the same pairing under(lambda a) tensor x=a tensor(lambda x), by conjugate linearity in the first argument and complex linearity of Phi in the second argument. Right B-linearity follows because every Phi(a) is B-linear. A positive complex-linear map preserves star: it sends the positive/negative parts of each self-adjoint element to self-adjoint elements, and then uses real/imaginary decomposition. Together with module star symmetry this gives Hermiticity. The separately proved CP vector-Gram lemma gives the displayed positive quadratic value, including an empty family. No multiplicativity of Phi is used.

## Depends on

- [C-star modules with a specified norm](../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [Completely positive maps between matrix-ordered spaces](completely-positive-map.md)
- [End](../../not-yet-classified/adjointable/end.md)

## Proof depends on

- [A CP finite Gram matrix has nonnegative module quadratic value](correspondences/cp-gram-vector-positivity.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Definition13.1.1, Examples13.2.4(b) and §13.7.2(b), CP-induced form.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), §II.6.9 complete positivity and positive maps.

- E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*,
  Cambridge University Press, 1995, Chapter 5, “The KSGNS construction”,
  discussion preceding Theorem 5.6 and Theorem 5.6.
- [Source scope and checked module/modular references](../../../../sources/hilbert-cstar-module-reference-evidence.md)

## Related statements

- [Cauchy–Schwarz and the radical of the CP tensor form](correspondences/cp-form-cauchy-schwarz-and-radical.md)
