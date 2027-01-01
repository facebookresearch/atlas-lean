# Surrogate variable model of expression heterogeneity

Let $m,n,L$ be nonnegative integers. On array $j \in \{1,\dots,n\}$ the primary variable has
value $y_j$ in an arbitrary set $Y$. Each gene $i \in \{1,\dots,m\}$ has a baseline
$\mu_i \in \mathbb{R}$ and a response function $f_i : Y \to \mathbb{R}$. Each unmodeled factor
$\ell \in \{1,\dots,L\}$ has an effect vector $g_\ell \in \mathbb{R}^n$ across arrays and a
coefficient $\gamma_{\ell i} \in \mathbb{R}$ for gene $i$ (zero if the factor does not affect
that gene).

For any matrix of gene-specific noise $e^* \in \mathbb{R}^{m \times n}$, the **expression
matrix** $x \in \mathbb{R}^{m \times n}$ is defined by

$$x_{ij} = \mu_i + f_i(y_j) + \sum_{\ell=1}^L \gamma_{\ell i}\, g_{\ell j} + e^*_{ij}.$$

The sum is the **expression heterogeneity**, the contribution of the unmodeled factors shared
across genes. It is zero when $L=0$. The definition permits empty sets of genes or arrays and
imposes neither an ordering on $m,n$ nor an independence condition on the noise.

The [surrogate variable lemma](../exists-surrogate-variables.md) represents this sum using
$K \le L$ orthonormal vectors $h_k \in \mathbb{R}^n$, with $K \le n$. One can take the
[right singular vectors with nonzero singular values](../surrogate-variables-of-svd.md)
(from a [singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)) of the
heterogeneity matrix $\Gamma G$, where $\Gamma_{i\ell}=\gamma_{\ell i}$ and $G_{\ell j}=g_{\ell j}$.
This [reparametrization](../exists-expression-eq.md) leaves the expression matrix unchanged
with the same noise.

## Remarks

The source's claims beyond the statement above. In the expression study $n < m$ and the
$e^*_{ij}$ are gene-specific noise, approximately independent across genes. The unmodeled
factors can induce dependence across genes. Surrogate variables estimated from data need not
span the row space of $\Gamma G$: a factor missed by the estimate remains in the residual,
so adjustment by estimated surrogate variables removes this dependence only to the extent
that their span captures the row span of $\Gamma G$.
(Leek and Storey 2007, Materials and Methods, model and surrogate-variable reparametrization.)

## Sources

- J. T. Leek and J. D. Storey, "Capturing Heterogeneity in Gene Expression Studies by Surrogate Variable Analysis", PLoS Genetics (2007), <https://doi.org/10.1371/journal.pgen.0030161> (PMC1994707).
