# Zeros at inverse units under polynomial reversal

Let $\varphi:R\to S$ be a unital homomorphism from a unital semiring to a commutative unital semiring. Fix a unit $u\in S$ and let $f\in R[X]$. Write $f_\varphi$ for the image of $f$ under the coefficient map. Then

$$(\operatorname{rev}(f))_\varphi(u^{-1})=0\quad\Longleftrightarrow\quad f_\varphi(u)=0.$$

No injectivity of $\varphi$ or field structure on $S$ is required. The zero on each side is the zero of the target semiring.

## Sources

- Jayadev Acharya, Hirakendu Das, Olgica Milenkovic, Alon Orlitsky and Shengjun Pan, [*String Reconstruction from Substring Compositions*](https://arxiv.org/pdf/1403.2439v1), arXiv:1403.2439v1 (2014), proof of Lemma 12, p. 11, for the passage between nonzero complex roots and their reciprocals in the discussion of cyclotomic polynomials. The equivalence after a coefficient map at a unit of a commutative semiring is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eval₂_reverse_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L335 "Polynomial.eval₂_reverse_eq_zero_iff").
