# Leading coefficient terms from dominant poles

Let $0<r<R$. Suppose $F$ is meromorphic on a neighbourhood of $|z|\le R$, holomorphic away from its genuine poles, and holomorphic at $0$. Suppose its pole set in the closed disc is nonempty and all those poles lie on $|z|=r$. Let $m$ be the largest of their orders and $A_m$ the set of poles of order $m$. For $\alpha\in A_m$ put

$$C_\alpha=\frac{\lim_{z\to\alpha}(1-z/\alpha)^mF(z)}{(m-1)!}.$$

As $n\to\infty$, the leading terms at that exponential scale satisfy the additive estimate

$$[z^n]F(z)=n^{m-1}\sum_{\alpha\in A_m}C_\alpha\alpha^{-n}+O\!\left(r^{-n}n^{m-2}\right).$$

The sum of the leading terms can cancel; the estimate is not in general an asymptotic equivalent.


## Expansion

Use the same statement prerequisites for [meromorphic normal form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean) and [negative order at a pole](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L97) as in the disc expansion. Retain only the degree-$m-1$ monomials, using the negative of the leading residue coefficient. Terms from lower-order poles and lower degrees go into the additive error. When $m=1$ there are no lower-degree terms; the outer-circle error alone is $O(r^{-n}/n)$ because $r<R$.

## Proof depends on

- [Residue polynomial for a pole under coefficient extraction](pole-residue-polynomial.md)
- [Meromorphic coefficient expansion on a disc](meromorphic-disc-coefficients.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Lemma 3.6, Proposition 3.7, and the discussion of poles of equal modulus and order, pp. 80–82](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, discussion of contributions of equal modulus and cancellation, pp. 263–264](https://ac.cs.princeton.edu/home/AC.pdf).
