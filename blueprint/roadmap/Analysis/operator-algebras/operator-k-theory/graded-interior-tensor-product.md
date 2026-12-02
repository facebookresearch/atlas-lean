# The completed graded interior tensor product

Let $D,B$ be explicitly graded, possibly nonunital complex C-star
algebras. Let $E$ be a complete right Hilbert $D$-module and $F$ a
complete right Hilbert $B$-module. Inner products are conjugate-linear
in the first variable and linear in the second, and
$\|\xi\|^2=\|\langle\xi,\xi\rangle\|$ uses the original coefficient norm.

A grading on $E$ is a complex-linear isometric involution $\Gamma_E$
with

$$

 \Gamma_E(\xi d)=\Gamma_E(\xi)\gamma_D(d),\qquad
 \langle\Gamma_E\xi,\Gamma_E\eta\rangle
     =\gamma_D(\langle\xi,\eta\rangle),

$$

and similarly for $F$. Let
$\phi:D\to\mathcal L_B(F)$ be a graded nonunital star representation;
it need not be nondegenerate.

Start with the algebraic balanced tensor product. Its $B$-valued form is

$$

 \langle\xi\otimes\eta,\xi'\otimes\eta'\rangle
   =\langle\eta,\phi(\langle\xi,\xi'\rangle)\eta'\rangle.

$$

The form is positive on arbitrary finite sums. Quotienting its zero-norm
radical and completing gives the right Hilbert $B$-module
$E\widehat\otimes_\phi F$. Its pure vectors have dense linear span and
satisfy

$$

 (\xi d)\otimes\eta=\xi\otimes\phi(d)\eta,\qquad
 \Gamma(\xi\otimes\eta)=\Gamma_E\xi\otimes\Gamma_F\eta.

$$

The grading descends through the actual radical and completion.

For homogeneous $\xi$, the creation operator
$T_\xi:F\to E\widehat\otimes_\phi F$, $T_\xi\eta=\xi\otimes\eta$, is
bounded and adjointable, with

$$

 T_\xi^*(\xi'\otimes\eta)=\phi(\langle\xi,\xi'\rangle)\eta.

$$

These are operators on the constructed completed tensor product.

Zero modules, nonunital coefficients and degenerate coefficient
representations are included.

## Depends on

- [Norm-compatible right C-star modules](../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md).
- [Right coefficient-valued inner product](../../not-yet-classified/right/right-inner.md).
- [Adjointable module endomorphisms](../../not-yet-classified/adjointable/end.md).
- [Hilbert-module grading](../../not-yet-classified/module/cstar-module-grading.md).
- [Homomorphisms of graded C-star algebras](../../not-yet-classified/grading/hom.md).
- [Induced grading on adjointable endomorphisms](../../not-yet-classified/module/operator-grading.md).

## Proof depends on

- [Actual ungraded completed tensor](../../not-yet-classified/completion/completed-tensor.md).
- [Completed tensor C-star module](../../not-yet-classified/completion/completed-cstar-module.md).
- [Module rank-one operators](../../not-yet-classified/compact/rank-one.md).
- [Completed standard module](../../not-yet-classified/standard/standard.md).

## Expansion

Source and establish the full countability lemma: if both input modules
are countably generated, then their completed interior tensor product is
countably generated. The representation may be degenerate and the
coefficient algebras need not be unital or sigma-unital.

Keep the coefficient algebras and module carriers independent, including
zero modules and degenerate coefficient representations.

Separate the graded Hilbert-module input, balanced algebraic tensor,
positive Gram form, radical, and completion. Construct the grading and
creation operators from those values. The final characteristic laws
describe this construction; they are not supplied as an output hypothesis.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../sources/functional-analysis-operator-k-foundations.md#graded-interior-tensor-scope).
