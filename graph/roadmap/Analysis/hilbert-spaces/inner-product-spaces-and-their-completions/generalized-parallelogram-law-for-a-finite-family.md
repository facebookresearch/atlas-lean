# Generalized parallelogram law for a finite family

Let $x_1,\ldots,x_n$ be vectors in a real or complex Hilbert space, where $n\ge1$. Their pairwise squared distances satisfy

$$\sum_{1\le j<k\le n}\|x_j-x_k\|^2+\left\|\sum_{j=1}^n x_j\right\|^2=n\sum_{j=1}^n\|x_j\|^2.$$

Every unordered pair is counted once, and the vectors need not be orthogonal. In particular, with $m=n^{-1}\sum_j x_j$, the sum of pairwise squared distances is $n\sum_j\|x_j-m\|^2$. It vanishes precisely when all the vectors coincide. For two vectors the displayed formula is the usual parallelogram identity.

## Depends on

- [Hilbert space](hilbert-space.md): the norm comes from the inner product: $\|x\|^2=\operatorname{Re}\langle x,x\rangle$.

## Proof depends on

- [Self-pairing as a squared seminorm](self-pairing-as-a-squared-seminorm.md): $\langle x,x\rangle=\|x\|^2$, so $\|x\|^2=\operatorname{Re}\langle x,x\rangle$.
- The inner product is additive in each argument over finite sums (Mathlib, `sum_inner`, `inner_sum`), and the real part is additive, so the real part of a finite sum is the sum of the real parts (Mathlib, `RCLike.reLm`, `map_sum`).
- $\operatorname{Re}\langle y,x\rangle=\operatorname{Re}\langle x,y\rangle$ (Mathlib, `inner_re_symm`), from conjugate symmetry (Mathlib, `inner_conj_symm`).
- [Reindexing a finite sum by a bijection](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): reindexing a finite sum along a bijection, for transposing the pairs with $j>k$ onto those with $j<k$.
- Each index lies in exactly $n-1$ unordered pairs: removing it from the index set leaves $n-1$ elements (Mathlib, `Finset.card_erase_of_mem`).
- The squared norm of a difference, $\|x-y\|^2=\|x\|^2-2\operatorname{Re}\langle x,y\rangle+\|y\|^2$ (Mathlib, `norm_sub_sq`).
- For the centroid, $\langle n m,m\rangle=n\langle m,m\rangle$ with $n$ real (Mathlib, `inner_smul_real_left`) and $\|n m\|=n\|m\|$ (Mathlib, `norm_smul`).
- [Parallelogram law for a seminorm induced by a Hermitian form](parallelogram-law-for-induced-seminorms.md): the parallelogram identity for two vectors, the case $n=2$.
- Squares of reals are nonnegative (Mathlib, `sq_nonneg`), and a finite sum of nonnegative reals vanishes only when every term does (Mathlib, `Finset.sum_eq_zero_iff_of_nonneg`).
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): definiteness of the norm: $\|x-y\|=0$ only for $x=y$.

## Expansion

- Check the two-vector identity and the exercise against G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §0.3, (0.47) and Problem 0.19.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=37), AMS Graduate Studies in Mathematics 157 (2014), §0.3, for the setting: Problem 0.19, printed p. 25, poses the finite-family identity in a complex Hilbert space as an exercise and names (0.47), printed p. 23, as its two-vector case. The main result is derived here.
