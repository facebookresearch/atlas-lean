# Functor from a one-object category given by endomorphisms

Let $M$ be a monoid, $X$ an object of a category $\mathsf{C}$, and $\varphi \colon M \to \operatorname{End}(X)$ a monoid homomorphism, where $\operatorname{End}(X)$ has product $f \cdot g = f \circ g$. There is a functor $\mathrm{B}M \to \mathsf{C}$ sending the unique object to $X$ and each element $a \in M$ to the endomorphism $\varphi(a)$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.SingleObj.functor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SingleObj.lean#L155 "CategoryTheory.SingleObj.functor").
