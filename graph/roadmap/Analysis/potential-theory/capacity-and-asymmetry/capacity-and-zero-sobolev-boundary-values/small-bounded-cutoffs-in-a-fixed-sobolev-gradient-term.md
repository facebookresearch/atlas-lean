# Small bounded cutoffs in a fixed Sobolev gradient term

**Lemma (Kinnunen, §4.5, proof of Theorem 4.34, step (3), p. 116).** Fix an integer $n\ge 1$, an exponent $1<p<\infty$, and a real Sobolev function $u\in W^{1,p}(\mathbb R^n)$ with weak gradient $\nabla u$. Let $(v_j)_{j\ge 1}$ be real Sobolev functions in $W^{1,p}(\mathbb R^n)$ with $0\le v_j\le 1$ Lebesgue-almost everywhere and $v_j\to 0$ in $L^p(\mathbb R^n)$. Then there is a subsequence $(v_{j_k})_{k\ge 1}$ converging to zero almost everywhere such that

$$
\lim_{k\to\infty}\lVert v_{j_k}\nabla u\rVert_{L^p(\mathbb R^n)}=0.
$$

Take an almost-everywhere convergent subsequence from the $L^p$ convergence. The integrands $|v_{j_k}|^p|\nabla u|^p$ then converge to zero almost everywhere and are bounded by the integrable function $|\nabla u|^p$. Dominated convergence makes their integrals, which are the $p$th powers of the displayed norms, tend to zero.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, proof of Theorem 4.34, step (3), p. 116](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=119), the subsequence and dominated-convergence estimate for $v_i\nabla u$.
