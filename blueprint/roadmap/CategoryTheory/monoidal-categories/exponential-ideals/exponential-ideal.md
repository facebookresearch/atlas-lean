# Exponential ideal

Let $\mathcal C$ be a category with a chosen cartesian monoidal structure and a closed
structure for its left tensor functors. Let $i:\mathcal D\to\mathcal C$ be a functor,
with $\mathcal C,\mathcal D$ in the same hom-universe.

The functor $i$ is an **exponential ideal** if its essential image is closed under
exponentiation by arbitrary objects of $\mathcal C$:

$$
B\in\operatorname{EssIm}(i)\quad\Longrightarrow\quad
B^A\in\operatorname{EssIm}(i)\qquad(A\in\mathcal C).
$$

Here $B\in\operatorname{EssIm}(i)$ means that $B$ is isomorphic to $iD$ for some
$D\in\mathcal D$. No full faithfulness, reflectivity, product structure or closedness on
$\mathcal D$ is required by the class.

## Sources

- Mathlib, [`CategoryTheory.ExponentialIdeal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Ideal.lean#L47 "CategoryTheory.ExponentialIdeal"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Ideal`.
