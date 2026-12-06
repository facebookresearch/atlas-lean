# The reflector of an exponential ideal preserves binary products

Let $i:\mathcal D\to\mathcal C$ be a reflective functor between categories in the same
hom-universe, and write $L=\operatorname{reflector}(i)$ for its chosen left adjoint.
Assume that $\mathcal C,\mathcal D$ have chosen cartesian monoidal structures,
$\mathcal C$ has a closed structure for its left tensor functors and a braiding, and
$i$ is an exponential ideal.

Then $L$ preserves binary products:

$$
\mathrm{prodComparison}_{L,A,B}:L(A\times B)\longrightarrow LA\times LB
$$

is an isomorphism for every $A,B\in\mathcal C$. The conclusion is preservation of limits
of the discrete walking-pair shape. No closed structure on $\mathcal D$ is a hypothesis;
chosen finite products there suffice. The canonical cartesian braiding on $\mathcal C$
is an admissible choice of the braiding.

## Sources

- Mathlib, [`CategoryTheory.preservesBinaryProducts_of_exponentialIdeal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Ideal.lean#L316 "CategoryTheory.preservesBinaryProducts_of_exponentialIdeal"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Ideal`.
