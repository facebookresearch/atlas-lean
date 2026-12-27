# Inversion identifies a groupoid with its opposite

Let $\mathcal G$ be a groupoid. There is an equivalence $J\colon\mathcal G\to\mathcal G^{\mathrm{op}}$ with

$$
J(x)=x^{\mathrm{op}},\qquad J(f\colon x\to y)=(f^{-1})^{\mathrm{op}}\colon x^{\mathrm{op}}\to y^{\mathrm{op}}.
$$

The inverse functor takes $x^{\mathrm{op}}$ to $x$ and $g^{\mathrm{op}}\colon x^{\mathrm{op}}\to y^{\mathrm{op}}$ to $g^{-1}\colon x\to y$, where $g\colon y\to x$ is an arrow of $\mathcal G$. The unit and counit have identity components.

## Sources

- The mathlib Community, *mathlib4*, [`CategoryTheory.Groupoid.invEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid.lean#L104-L110).
