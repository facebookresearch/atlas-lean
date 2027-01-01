# A Gram estimate for linear combinations of unit vectors

Let $N\ge0$, let $v_1,\dots,v_N$ be unit vectors in a real or complex inner product space and $a_1,\dots,a_N$ scalars, with $\|a\|_\infty=\max_j|a_j|$ for $N\ge1$ and $\|a\|_\infty=0$ for the empty family. Then

$$
\Bigl|\Bigl\|\sum_ja_jv_j\Bigr\|^2-\sum_j|a_j|^2\Bigr|\le\|a\|_\infty^2\sum_{i\ne j}|\langle v_i,v_j\rangle|.
$$

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md): inner products and their norms.

## Proof depends on

- The inner product of two finite sums expands into a double sum (Mathlib, `sum_inner`, `inner_sum`, `inner_smul_left`, `inner_smul_right`), and $\langle x,x\rangle=\|x\|^2$ (Mathlib, `inner_self_eq_norm_sq_to_K`).
- Splitting a finite double sum into its diagonal and off-diagonal parts (Mathlib, `Finset.sum_filter_add_sum_filter_not`), and the triangle inequality for finite sums (Mathlib, `norm_sum_le`).
- On the diagonal, $\overline{a_j}a_j=|a_j|^2$ (Mathlib, `RCLike.conj_mul`) and $\langle v_j,v_j\rangle=1$; off the diagonal, $|\overline{a_i}a_j\langle v_i,v_j\rangle|=|a_i|\,|a_j|\,|\langle v_i,v_j\rangle|\le\|a\|_\infty^2|\langle v_i,v_j\rangle|$ (Mathlib, `norm_mul`, `RCLike.norm_conj`). For the empty family both sides are $0$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
