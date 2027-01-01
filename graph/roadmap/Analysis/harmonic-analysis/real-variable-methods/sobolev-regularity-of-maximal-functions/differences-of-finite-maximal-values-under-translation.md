# Differences of finite maximal values under translation

Let $n\ge 1$ and let $f:\mathbb R^n\to\mathbb R$ be locally Lebesgue-integrable. For $a\in\mathbb R^n$ put $f_a(y)=f(y+a)$. Write $Mu(x)$ for the supremum over all $r>0$ of the Lebesgue averages of $|u|$ on the open Euclidean balls $B(x,r)$ centered at $x$.

For every $a\in\mathbb R^n$ and every $x\in\mathbb R^n$ for which both $Mf(x)$ and $Mf(x+a)$ are finite,

$$
\big|Mf(x+a)-Mf(x)\big|\le M(f_a-f)(x).
$$

The difference on the left is taken in $\mathbb R$. The estimate is pointwise at every such pair of centers.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md)

## Proof depends on

- [Centered ball averages under addition and translation](centered-ball-averages-under-addition-and-translation.md)

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.4, inequality (5.5) and its difference-quotient proof, printed p. 123; Theorem 5.3(2), p. 122, and §2.5, Theorem 2.32, pp. 51–54 (not read; unverified).
