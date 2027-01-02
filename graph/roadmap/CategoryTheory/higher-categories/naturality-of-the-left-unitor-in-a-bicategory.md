# Naturality of the left unitor in a bicategory

Let $a,b$ be objects of a bicategory, $f,g:a\to b$ parallel one-cells
and $\eta:f\Rightarrow g$ a two-cell. Write $1_a$ for the identity
one-cell and $\lambda_f:1_a\gg f\Rightarrow f$ for the forward two-cell
of the left unitor, and likewise for $g$. In both one-cell and two-cell
composites, $u\gg v$ means first $u$, then $v$.

Left whiskering of $\eta$ by $1_a$ gives the two-cell
$1_a\triangleleft\eta:1_a\gg f\Rightarrow 1_a\gg g$. The following
composites from $1_a\gg f$ to $g$ agree:

$$
(1_a\triangleleft\eta)\gg\lambda_g=\lambda_f\gg\eta.
$$

## Sources

- Mathlib, [`CategoryTheory.Bicategory.leftUnitor_naturality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L371-L374).
