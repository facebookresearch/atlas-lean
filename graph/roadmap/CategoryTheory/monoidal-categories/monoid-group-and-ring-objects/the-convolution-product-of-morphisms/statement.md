# The convolution product of morphisms

In a monoidal category, fix a comonoid $M$ with comultiplication $\Delta_M$ and a monoid $N$ with multiplication $\mu_N$. Mathlib equips a copy of $\operatorname{Hom}(M,N)$, called `Conv M N`, with convolution. For $f,g$ in this copy the underlying arrow of their convolution product is $\mu_N\circ(f\otimes g)\circ\Delta_M$.

Source: Mathlib, [`CategoryTheory.Conv.mul_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Conv.lean#L41 "CategoryTheory.Conv.mul_eq").
