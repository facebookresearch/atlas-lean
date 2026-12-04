# The universal property of an ordinary left Kan extension

Let $\mathcal C,\mathcal D,\mathcal H$ be ordinary categories, $L:\mathcal C\to\mathcal D$ and $F:\mathcal C\to\mathcal H$ functors, and $F':\mathcal D\to\mathcal H$ a functor with a natural transformation $\alpha:F\Rightarrow F'\circ L$. The pair $(F',\alpha)$ is a left Kan extension of $F$ along $L$ when, for every $G:\mathcal D\to\mathcal H$ and $\eta:F\Rightarrow G\circ L$, there is a unique natural transformation $\theta:F'\Rightarrow G$ with

$$
(\theta L)\circ\alpha=\eta.
$$


Equivalently, $(F',\alpha)$ is initial in the category of such left extensions. The native predicate asserts existence of this universal structure.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.IsLeftKanExtension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean), the named declaration and its defining fields or comparison construction.
