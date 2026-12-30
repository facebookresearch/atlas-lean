# The leading term of a Laurent series

Let $k$ be a field, let $k[[t]]$ be the formal power series ring in one variable, and let $k((t))$ be its fraction field. A nonzero element $f$ of $k((t))$ has a unique expansion

$$f=\sum_{j=N}^{\infty}a_jt^j,\qquad N\in\mathbb Z,\quad a_j\in k,\quad a_N\ne 0.$$

The integer $v_t(f)=N$ is the **$t$-adic order** of $f$, the element $a_N\in k$ is its **leading coefficient**, and $a_Nt^N$ is its **leading term**. Thus $t^{-N}f$ is a unit of $k[[t]]$ whose constant term is $a_N$. The zero series has no leading term. This definition does not require any restriction on the characteristic of $k$.

## Depends on

- [Field](../field.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. See the notation and conventions on p. 3 of arXiv:1303.1005v2 for the fraction-field notation, and the paragraph immediately before Theorem 5.1, p. 13, for the order of a one-variable power series. The Laurent-series definition extends this order by allowing negative exponents.
