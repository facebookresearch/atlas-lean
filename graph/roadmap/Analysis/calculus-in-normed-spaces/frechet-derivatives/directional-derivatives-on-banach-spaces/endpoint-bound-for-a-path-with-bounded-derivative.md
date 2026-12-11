# Endpoint bound for a path with bounded derivative on the unit interval

Let $E$ be a real normed vector space, $g,v:\mathbb R\to E$, and $C\in\mathbb R$. Suppose that at every $t\in[0,1]$ the derivative of $g$ **within** $[0,1]$ exists and is $v(t)$, and that $\|v(t)\|\le C$ for every $0\le t<1$. Then

$$\|g(1)-g(0)\|\le C.$$

## Sources

- [Mathlib’s unit-interval mean-value bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L346 "norm_image_sub_le_of_norm_deriv_le_segment_01'"), at the pinned revision.
- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=8), §13.2, Theorem 13.4, p. 385, states the Banach-valued interval bound for continuously differentiable paths.
