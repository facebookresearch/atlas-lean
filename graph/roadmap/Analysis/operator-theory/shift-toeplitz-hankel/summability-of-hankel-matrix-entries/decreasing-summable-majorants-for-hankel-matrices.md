# A decreasing summable majorant gives a Hilbert–Schmidt Hankel operator

Use indices $i,j,n=0,1,2,\ldots$. Let $k_n$ be complex numbers and suppose $|k_n|\le c_n$ for a nonnegative nonincreasing sequence $(c_n)$ with $C=\sum_{n\ge0}c_n<\infty$. Then the Hankel matrix $K_{ij}=k_{i+j}$ defines a Hilbert–Schmidt operator $K$, $(Kx)_i=\sum_j k_{i+j}x_j$, on the complex space $\ell^2$ of square-summable sequences indexed by $0,1,2,\ldots$; this $K$ is the Hankel operator $H_k$ with symbol $k$. Its Hilbert–Schmidt norm $\|K\|_{\mathrm{HS}}=\bigl(\sum_{i,j}|k_{i+j}|^2\bigr)^{1/2}$ satisfies $\|K\|_{\mathrm{HS}}\le C$.

## Depends on

- [Hilbert–Schmidt matrix](../../compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)
- [Hilbert–Schmidt operator on ℓ²](../../compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md)
- [Hankel operator with absolutely summable symbol](../hankel-operators/hankel-operator.md)
- [Matrix entries of the Hankel operator](../hankel-operators/hankel-operator-apply.md), for $(H_kx)_i=\sum_jk_{i+j}x_j$ when $\sum_n|k_n|<\infty$, which identifies $K$ with $H_k$.

## Proof depends on

- [A term of a nonnegative nonincreasing sequence, times its number of predecessors including itself, is at most the sum of the sequence](weighted-term-bound-for-a-nonincreasing-sequence.md), for $c_n\le C/(n+1)$.
- [The squared Hilbert–Schmidt sum of a Hankel matrix is the sum of its squared symbol weighted by the anti-diagonal lengths](hilbert-schmidt-sum-of-a-hankel-matrix.md), for $\|K\|_{\mathrm{HS}}^2=\sum_n(n+1)|k_n|^2$.
- [Squared Hilbert–Schmidt norm of a matrix](../../compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md), for the norm being bounded.
- [Operator with Hilbert–Schmidt matrix is the operator of its matrix](../../compact-and-fredholm/hilbert-schmidt-operators/eq-hs-operator-of-is-hilbert-schmidt-mat.md), for the coordinate formula of the operator defined by the Hilbert–Schmidt matrix $K$.

## Expansion

- Settle the two lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.
- Check the setting against [Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical], §6.3, Problem 6.14, second bullet, printed p. 169.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Problem 6.14, second bullet, printed p. 169, for the setting: a Hankel matrix on $\ell^2$ whose entries are dominated by a decreasing summable sequence. The main result, with the zero-based indices and the constant $C$ above, is derived here.
