# Hermite derivative congruence at the reduced index

Let $m\ge 3$ be an odd integer, let $n,j\ge 0$ be integers, and let $r$ be the unique integer with $0\le r<m$ and $n\equiv r\pmod m$. Define the probabilists’ Hermite polynomials by $\mathrm{He}_0=1$, $\mathrm{He}_1=x$, and $\mathrm{He}_{k+1}=x\mathrm{He}_k-k\mathrm{He}_{k-1}$ for integers $k\ge 1$. Write $\mathrm{He}_k^{(j)}$ for the $j$-th formal derivative, with order zero leaving the polynomial unchanged. Then the following congruence holds coefficientwise in $\mathbb Z[x]$:

$$
\mathrm{He}_n^{(j)}(x)\equiv x^{n-r}\mathrm{He}_{r}^{(j)}(x)\pmod m.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

- [Hermite index shift modulo an odd integer](hermite-shift-mod-odd-integer.md)

## Sources

- Codruţ Grosu and Corina Grosu, "The irreducibility of some Wronskian Hermite polynomials", Indagationes Mathematicae (N.S.) 32 (2021), 456–497, doi:10.1016/j.indag.2020.12.004; arXiv:2007.00065v1, §5, equation (23) and its proof within the proof of Theorem 8, pp. 18–19.
