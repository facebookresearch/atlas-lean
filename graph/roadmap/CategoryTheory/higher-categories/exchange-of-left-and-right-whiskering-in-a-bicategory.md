# Exchange of left and right whiskering in a bicategory

Let $a,b,c$ be objects of a bicategory. Let $f,g:a\to b$ and
$h,i:b\to c$ be one-cells, and let $\eta:f\Rightarrow g$ and
$\theta:h\Rightarrow i$ be two-cells. Write $u\gg v$ for composition
in the order first $u$, then $v$, for both one-cells and two-cells.

For $p$ equal to $f$ or $g$, write $p\triangleleft\theta$ for left
whiskering, from $p\gg h$ to $p\gg i$. For $q$ equal to $h$ or $i$,
write $\eta\triangleright q$ for right whiskering, from $f\gg q$ to
$g\gg q$. The exchange law is the equality of two-cells from $f\gg h$
to $g\gg i$:

$$
(f\triangleleft\theta)\gg(\eta\triangleright i)
=(\eta\triangleright h)\gg(g\triangleleft\theta).
$$

## Sources

- Mathlib, [`CategoryTheory.Bicategory.whisker_exchange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L112-L116).
