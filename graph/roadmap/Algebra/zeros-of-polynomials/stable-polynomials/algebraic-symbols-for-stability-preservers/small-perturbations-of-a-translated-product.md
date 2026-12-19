# Small perturbations of a translated product preserve stability

Let $n\ge1$ be an integer, $\kappa\in\mathbb Z_{\ge0}^n$ and $H=\{u\in\mathbb C:\operatorname{Im}u>0\}$. Fix $W\in H^n$. Let $f\in\mathbb C[z_1,\ldots,z_n]$ have degree at most $\kappa_j$ in each $z_j$ separately, allowing $f=0$. Put

$$
A_W(z)=\prod_{j=1}^n(z_j+W_j)^{\kappa_j}.
$$

There is a real $\varepsilon_0>0$ such that

$$
\frac{|f(z)|}{|A_W(z)|}<\frac{1}{\varepsilon_0}
\qquad\text{whenever }\operatorname{Im}z_j\ge0\text{ for all }j.
$$

For every real $0<\varepsilon<\varepsilon_0$, the polynomial $A_W+\varepsilon f$ has no zero on this closed product of half-planes and in particular is stable. Individual $\kappa_j$ may be zero.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Stable polynomials](../is-stable.md)

## Proof depends on

- Expansion in the shifted variables $z_j+W_j$ respects each separate degree bound.
- For $\operatorname{Im}z_j\ge0$, one has $|z_j+W_j|\ge\operatorname{Im}W_j>0$. The estimate uses the triangle inequality for finite sums and the reverse triangle inequality.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://arxiv.org/pdf/0809.0401v3), arXiv:0809.0401v3 (13 March 2009), degree conventions, p. 2, and Lemma 3.1 with the two closed-half-plane estimates in its proof, p. 12. The [arXiv record](https://arxiv.org/abs/0809.0401v3) identifies this as the final version for *Inventiones Mathematicae* and gives the journal reference.
- Mathlib, [`Complex.im_le_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L204-L205 "Complex.im_le_norm"), for the complex modulus bound only.
