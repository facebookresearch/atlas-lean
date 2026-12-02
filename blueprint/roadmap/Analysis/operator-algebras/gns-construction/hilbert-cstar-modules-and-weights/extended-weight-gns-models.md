# Extended weights and a common GNS model

Let $\phi$ be an extended positive weight on a possibly nonunital complex C-star
algebra $A$. Put $n_\phi=\{x:\phi(x^*x)<\infty\}$ and
$q_\phi(x)=\phi(x^*x)$, a finite real number on this domain. Define
$R_\phi(x,y)=(q_\phi(x+y)-q_\phi(x-y))/4$ and
$P_\phi(x,y)=R_\phi(x,y)+iR_\phi(ix,y)$.
The positive semidefinite form gives the null subspace
$N_\phi=\{x:q_\phi(x)=0\}$ and Hilbert completion
$H_\phi=\overline{n_\phi/N_\phi}$ with dense map $\Lambda_\phi$.
Its norm satisfies $\|\Lambda_\phi(x)\|^2=q_\phi(x)$.
Left multiplication induces the bounded star representation
$\pi_\phi(a)\Lambda_\phi(x)=\Lambda_\phi(ax)$.

For the finite weight associated with a positive functional $f$, the unique
unitary from $H_{\phi_f}$ to the functional GNS space sends
$\Lambda_{\phi_f}(a)$ to the functional GNS class of $a$ and intertwines the
representations. Faithfulness and normalization of $f$ are not required.

## Depends on

- [Extended positive weights](../../../not-yet-classified/weight/weight.md)
- [Finite square domains](../../../not-yet-classified/weight/finite-square-domain.md)
- [Functional GNS space](../../../not-yet-classified/unitization-comparison/to-gns.md)
- [Positive functionals as finite weights](positive-functionals-as-weights.md)

## Proof depends on

- [Functional GNS pairing](../../../not-yet-classified/unitization-comparison/to-gns-inner.md)
- [Dense functional GNS image](../../../not-yet-classified/unitization-comparison/dense-range-to-gns.md)
- [Completion of C-star modules](../../../not-yet-classified/completion/completion-cstar-module.md)

## Expansion

Separate the finite-square submodule, polarized pre-inner product, radical
quotient, completion, dense map and bounded left representation. Then isolate
the functional/weight comparison through its inner-product formula and dense
isometry extension. Reuse the canonical constructor pages as they become
available; an injective GNS map requires an additional faithfulness theorem.

The general C-star-weight reference must be verified for the full stated scope;
no lower semicontinuity, density or faithfulness assumption is substituted.

## Sources

- [Source scope and checked module/modular references](../../../../../sources/hilbert-cstar-module-reference-evidence.md)

## Background reading

- G. J. Murphy, *C*-Algebras and Operator Theory*, Academic Press, 1990: positive functionals.
- A. Connes, *Noncommutative Geometry*, Academic Press, 1994: weights on von Neumann algebras.
