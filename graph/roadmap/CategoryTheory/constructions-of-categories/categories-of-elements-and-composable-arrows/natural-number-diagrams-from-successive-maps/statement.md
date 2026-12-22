# Natural-number diagrams from successive maps

For a sequence $X_n$ of objects in a category and arrows $f_n:X_n\to X_{n+1}$ for all natural numbers $n$, there is a functor from the ordered category of natural numbers sending $n$ to $X_n$ and each successor arrow to $f_n$. Longer arrows act by composing the intervening maps.

Source: Mathlib, [`CategoryTheory.Functor.ofSequence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/OfSequence.lean#L103 "CategoryTheory.Functor.ofSequence").
