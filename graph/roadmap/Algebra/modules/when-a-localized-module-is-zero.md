# When a localized module is zero

Let $R$ be a commutative semiring, $S$ a multiplicative submonoid of
$R$, and $M,N$ modules over $R$. Suppose an $R$-linear map $g:M\to N$
exhibits $N$ as the localization of $M$ at $S$. In other words:

- Multiplication by each $s\in S$ is an automorphism of $N$.
- For every $y\in N$ there are $m\in M$ and $s\in S$ with $sy=g(m)$.
- If $g(m_1)=g(m_2)$, there is an $s\in S$ with $sm_1=sm_2$.

Then $N$ has just one element if and only if

$$
\forall m\in M,\quad \exists s\in S,\quad sm=0.
$$

The element $s$ may depend on $m$.

## Sources

- Mathlib, [`IsLocalizedModule.subsingleton_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L1372-L1376), with the [localization hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L536-L539).
