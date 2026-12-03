# Prefix-product estimate for HBC-admissible tuples

Let $a,d,m$ be positive integers and
$u_0 < \cdots < u_{m-1}$ positive integers satisfying
$\prod_{i=0}^{m-1}(1 - 1/u_i) \le a/(a+d) < \prod_{i=0}^{m-2}(1 - 1/u_i)$.
Put $\alpha = (a+d)/d$ and $F_j(t) = t^{2^j} - t^{2^{j-1}}$ for $j \ge 1$.
There is an index $1 \le \kappa \le m$ with
$a\prod_{i=0}^{\kappa-1} u_i + d \le d\alpha^{2^\kappa}$ such that
$a\prod_{i=0}^{m-1} u_i \le F_{m-\kappa}(d\alpha^{2^\kappa})$ if $\kappa < m$ and
$a\prod_{i=0}^{m-1} u_i \le d F_m(\alpha)$ if $\kappa = m$.

This is a form of the estimate used in the proof of Stone's Theorem 1.
