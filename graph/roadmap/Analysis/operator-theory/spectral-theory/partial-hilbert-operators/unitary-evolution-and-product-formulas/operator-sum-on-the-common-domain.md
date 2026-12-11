# Sum of two partial semilinear maps

Let $R$ and $S$ be rings, let $E$ be a left $R$-module and $F$ a left $S$-module, and let $\sigma:R\to S$ be a ring homomorphism. Suppose $f:D(f)\to F$ and $g:D(g)\to F$ are additive maps on $R$-submodules of $E$, both semilinear with respect to $\sigma$: multiplying an input by $r\in R$ multiplies its image by $\sigma(r)$. Their sum is the partial semilinear map given by

$$
D(f+g)=D(f)\cap D(g),\qquad (f+g)(x)=f(x)+g(x)\quad(x\in D(f+g)).
$$

## Sources

- [Mathlib, addition of partial semilinear maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearPMap.lean#L473-L482), `LinearPMap.instAdd`, with `LinearPMap.add_domain` and `LinearPMap.add_apply`.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., GSM 157, AMS, 2014, §2.2, p. 66, after (2.14): the linear-operator case on a separable complex Hilbert space, with both modules equal to that space and the scalar homomorphism the identity.
