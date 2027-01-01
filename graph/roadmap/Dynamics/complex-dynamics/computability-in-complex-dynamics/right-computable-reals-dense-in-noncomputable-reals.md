# Right-computable reals are dense in the noncomputable reals

A real number $\alpha$ is *computable* if there is a computable function $\phi: \mathbb{N} \to \mathbb{Z}$ (with $\mathbb{N} = \{1, 2, \dots\}$) such that $|\alpha - \frac{\phi(n)}{2^n}| < 2^{-n}$ for all $n$. Let $\mathbb{R}_\mathcal{C}$ denote the set of computable real numbers.

The [right-computable](right-computable-reals.md) real numbers lying in $\mathbb{R} \setminus \mathbb{R}_\mathcal{C}$ form a dense subset of $\mathbb{R}$: every nonempty open interval contains a right-computable real number that is not computable.

## Depends on

- [Right-computable real numbers](right-computable-reals.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

- Prove that there is a computable predicate $R(x, y)$ on $\mathbb{N} \times \mathbb{N}$, with at most one $y$ satisfying $R(x, y)$ for each $x$, such that $P(x) = \exists y\, R(x, y)$ is not computable (used without proof in Braverman and Yampolsky, Section 2, citing the undecidability of the halting problem).
- Prove that for such $R$ and $P$, $\alpha = 1 - \sum_{x=1}^\infty P(x)\,4^{-x}$ is not computable (Braverman and Yampolsky, Section 2, proof of Proposition 2.2).
- Prove that for such $R$, $\phi(n) = 1 - \sum_{x=1}^{n}\sum_{y=1}^{n} R(x, y)\,4^{-x}$ is a computable nonincreasing sequence of rationals (Braverman and Yampolsky, Section 2, proof of Proposition 2.2).
- Prove that for such $R$ and $P$, $\lim_{n\to\infty} \phi(n) = \alpha$ (Braverman and Yampolsky, Section 2, proof of Proposition 2.2).
- Prove that for rationals $p$ and $q > 0$, if $\alpha$ is right-computable and not computable then so is $q\alpha + p$ (used without proof in Braverman and Yampolsky, Section 2, proof of Proposition 2.2).

## Sources

- M. Braverman and M. Yampolsky, "Computability of Julia sets", Moscow Mathematical Journal 8 (2008), no. 2, 185–231, https://doi.org/10.17323/1609-4514-2008-8-2-185-231; read in arXiv:math/0610340v2 (the definition of computable real numbers and Proposition 2.2 with its proof in Section 2 of arXiv:math/0610340v2).
