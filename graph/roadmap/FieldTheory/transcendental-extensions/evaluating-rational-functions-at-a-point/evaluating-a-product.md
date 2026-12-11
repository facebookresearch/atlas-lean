# Evaluation of a product at a common regular point

Let $K$ and $L$ be fields, $\varphi:K\to L$ a unital field homomorphism and $a\in L$. For $P\in K[X]$ write $P_\varphi(a)$ for substitution of $a$ after applying $\varphi$ to every coefficient. Let $r,s\in K(X)$, and let $D_r,D_s$ be their reduced monic denominators. Suppose $D_{r,\varphi}(a)\ne0$ and $D_{s,\varphi}(a)\ne0$. Then total evaluation satisfies

$$E_{\varphi,a}(rs)=E_{\varphi,a}(r)\,E_{\varphi,a}(s).$$

The nonvanishing assumptions concern the two input denominators, not the values of the input functions themselves.

## Sources

- A. Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern, 2013/14, Remark 6.1(b), p. 51, Lemma and Definition 6.2(b), p. 52, and Exercise 6.12, p. 55, for evaluation where denominators are invertible and the product law on this domain. The pinned statement tests the reduced input denominators after the chosen field map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.eval_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/AsPolynomial.lean#L202 "RatFunc.eval_mul").
