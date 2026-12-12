# An entire function of polynomial growth is a polynomial of bounded degree

Let $n\ge 0$ be an integer and let $f:\mathbb C\to\mathbb C$ be entire. Suppose there are constants $C,R>0$ such that

$$|f(z)|\le C|z|^n\qquad\text{whenever }|z|\ge R.$$

Then there is a complex polynomial $P$ of degree at most $n$ such that $f(z)=P(z)$ for every $z\in\mathbb C$. The zero polynomial is allowed (its natural-number degree is $0$); when $n=0$ the conclusion is constancy.

The growth hypothesis is equivalently a bound $|f(z)|\le M(1+|z|)^n$ on the whole plane for some $M>0$. Indeed, outside the unit disc one has $(1+|z|)^n\le 2^n|z|^n$. Conversely, an exterior bound extends to the global one by enlarging its constant to dominate $|f|$ on the remaining compact disc.

## Related topics

- [Injective entire functions are affine](../exists-affine-of-differentiable-injectiv.md): its Lean proof uses the polynomial-growth implication after establishing a bound at infinity.
- [An entire function with a polynomial derivative is a polynomial](exists-polynomial-of-iterated-deriv-eq-p.md): that result assumes an exact identity for a derivative, not a growth bound for the function.

## Sources

- [Pinned Mathlib, `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Liouville.lean#L169-L195). The bound is at infinity, and the conclusion bounds the polynomial’s natural-number degree.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=80), v1.10 (November 5, 2026), §3.3. The implication with the equivalent global bound is posed as an exercise in Exercise 3.3.29, printed p. 80. The preceding Cauchy estimates are Theorem 3.3.8, p. 79.
