# The two-step scheme strictly increases the objective

Along a two-step ascent the upper
envelope $k \mapsto \max_i f_i(x_k)$ is strictly increasing.

## Remarks

In general, if $\alpha$ is a preorder and $f \colon \mathbb{N} \to \alpha$ satisfies $f(n) < f(n + 1)$ for every $n \in \mathbb{N}$, then $f$ is strictly monotone.

## Sources

- L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306, section "Results and Discussion", subsection "Convergent LOVO algorithms for protein alignment" and Figure 1(c).
- Mathlib, [`strictMono_nat_of_lt_succ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Basic.lean#L577 "strictMono_nat_of_lt_succ"), for the remark.
