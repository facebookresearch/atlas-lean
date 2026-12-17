# The tensor form induced by a completely positive map

Let $A$ be a unital complex C-star algebra, $B$ a possibly nonunital complex
C-star algebra and $E$ a complete right Hilbert $B$-module with its given norm.
Let $\Phi:A\to\mathcal L_B(E)$ be completely positive and complex-linear.
Complete positivity means that finite matrix amplifications preserve positive
matrices. On $T=A\otimes_{\mathbb C}E$, define
$\langle a\otimes x,b\otimes y\rangle_\Phi
=\langle x,\Phi(a^*b)y\rangle_B$.

Its extension is well defined, compatible with the right $B$-action, Hermitian
and positive semidefinite. For $z=\sum_i a_i\otimes x_i$,
$\langle z,z\rangle_\Phi
=\sum_{i,j}\langle x_i,\Phi(a_i^*a_j)x_j\rangle_B\ge0$.
No finite-dimensionality, fullness, nonzero-module, unit in $B$ or
sigma-unitality assumption is imposed.

## Depends on

- [Right Hilbert C-star modules](../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [Adjointable endomorphism algebra](../../hilbert-c-star-modules/adjointable-operators-on-hilbert-c-modules/adjointable/end.md)

## Proof depends on

- [Completely positive finite Gram matrices](finite-gram/finite-gram-nonneg.md)
- [Right-module inner product](../../hilbert-c-star-modules/right-hilbert-c-modules-and-hilbert-spaces-as-mo/right/right-inner.md)

## Expansion

Separate sesquilinear extension, right-action compatibility, coefficient-valued
Gram positivity and the Cauchy–Schwarz estimate. A completely positive map is
not assumed multiplicative, so the homomorphism-based internal tensor product
does not alone construct this form.

## Sources

- E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*,
  Cambridge University Press, 1995, Chapter 5, “The KSGNS construction”,
  discussion preceding Theorem 5.6 and Theorem 5.6.
- [Source scope and checked module/modular references](../../../../../sources/hilbert-cstar-module-reference-evidence.md)
