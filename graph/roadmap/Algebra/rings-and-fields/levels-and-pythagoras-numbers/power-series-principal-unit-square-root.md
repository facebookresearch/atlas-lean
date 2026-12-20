# Power series with constant term one have a unique square root with constant term one

Let $k$ be a field of characteristic different from $2$, and let $k[[t]]$ be its formal power series ring in one variable. For every $u\in 1+t k[[t]]$ there is a unique $b\in 1+t k[[t]]$ such that $b^2=u$. The condition on $b$ specifies the root with constant term $1$, not the root with constant term $-1$.

## Depends on

- [Field](../field.md)

## Proof depends on

- [The leading term of a Laurent series](laurent-leading-term.md)

## Proof

Start with $b_0=1$. For each integer $n\geq 1$, suppose that the polynomial $b_{n-1}$ has constant term $1$ and that $u-b_{n-1}^2$ is divisible by $t^n$. Let $c_n$ be the leading coefficient of this difference if it has order exactly $n$, and let $c_n=0$ if it is zero or has higher order. Set $b_n=b_{n-1}+(c_n/2)t^n$. Since $b_{n-1}$ has constant term $1$, squaring $b_n$ changes the coefficient of $t^n$ by $c_n$ and leaves all lower coefficients unchanged. Thus $u-b_n^2$ is divisible by $t^{n+1}$. The coefficients of the $b_n$ stabilize in each degree, defining a series $b$ whose square agrees with $u$ in every degree.

If $b$ and $b'$ are two such roots, then $(b-b')(b+b')=0$. The series $b+b'$ has constant term $2$, so it is a unit and $b=b'$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. The proof of Lemma 5.2, pp. 13–14 of arXiv:1303.1005v2, uses that a formal power series with constant term $1$ is a square. The coefficient argument above spells out the one-variable case and the uniqueness of the root with that constant term.
