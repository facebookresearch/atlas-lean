# The filter projection is sufficient for the spike response

**Lemma (Paninski, §2.3, opening Markov-chain argument).** Let $X$ be a random stimulus in a finite-dimensional real inner product space, and let $S\in\{0,1\}$ indicate a spike. Suppose that $\mathbb{P}(S=1\mid X)=f(\langle k_1,X\rangle,\ldots,\langle k_r,X\rangle)$ almost surely for linearly independent filter vectors $k_1,\ldots,k_r$, with $r\ge 1$, and a measurable function $f:\mathbb{R}^r\to[0,1]$. Write $K$ for the span of the filters and $P_K$ for orthogonal projection onto $K$. Then $X$ and $S$ are conditionally independent given $P_KX$.

## Depends on

- [Linear–nonlinear spike model](linear-nonlinear-spike-model.md)

## Sources

- L. Paninski, *Convergence Properties of Some Spike-Triggered Analysis Techniques*, NeurIPS 2002 proceedings version, §1, equation (1), and §2.3, opening Markov-chain argument before Theorem 5. <https://proceedings.neurips.cc/paper_files/paper/2002/file/4aecfbe5d21e3f7912bf8eb29124423a-Paper.pdf>. Journal version: *Convergence properties of three spike-triggered analysis techniques*, Network: Comput. Neural Syst. 14 (2003), 437–464. <https://doi.org/10.1088/0954-898x_14_3_304>
