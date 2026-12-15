# Encoding a Fractran input as an integer trajectory

Let $F$ be a nonempty Fractran program and $n$ a positive input. With $b$ and the bases $b_i$ of $\mathcal A_F$, put

$$
L=\lceil\log_b(n+1)\rceil,\qquad N=n\prod_{j=0}^{L-1}b_j=n\,b^{L(L+1)/2}.
$$

The canonical trajectory starting at $N$ reaches $n$ after exactly $L$ steps and from that index follows the totalized Fractran trajectory of $n$. In particular, $N$ belongs to the sumset of $\mathcal A_F$ if and only if $F$ halts on $n$.

For $0\le i<L$ the residual is $n\prod_{j=i}^{L-1}b_j$: it has residue zero modulo $b_i$, so the next step just divides by $b_i$. At place $L$ the residual is $n$, with $b_L=b^{L+1}\ge b(n+1)>n+1$. It is therefore strictly below the exceptional value $b_L-1$. Forward simulation applies from then on. The earlier residuals were positive, and sumset membership is equivalent to reaching zero.

## Depends on

- [The canonical collection of a Fractran program](fractran-type-canonical-collection.md)

## Proof depends on

- [Forward simulation inside the Fractran range](fractran-forward-simulation.md)
- [Sumset membership is equivalent to reaching zero](mem-sumset-iff.md)

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see §4, Proposition 1 and the final paragraph of the proof of Theorem 2 (p. 10).
