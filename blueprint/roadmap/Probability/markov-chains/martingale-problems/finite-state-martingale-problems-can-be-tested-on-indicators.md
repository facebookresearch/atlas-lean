# Finite-state martingale problems can be tested on indicators

Let $E$ be a finite discrete state space and $Q$ a rate matrix on $E$,
with nonnegative off-diagonal entries and rows summing to zero. It acts
on real functions by $(Qf)(i)=\sum_{j\in E}Q_{ij}f(j)$. Let $X$ be an
adapted, càdlàg $E$-valued process. Then $X$ solves the martingale problem
for the graph $\{(f,Qf):f:E\to\mathbb R\}$ if and only if it passes the
martingale test for $(\mathbf 1_{\{i\}},Q\mathbf 1_{\{i\}})$ for every
$i\in E$.

The rational span of those pairs is a countable family from which each
pair in the graph is a bounded pointwise limit of a sequence. The
indicator pairs themselves suffice as **linear** martingale tests; they
need not themselves be a family with the direct approximation property.

## Proof

For $f:E\to\mathbb R$, write

$$f=\sum_{i\in E} f(i)\,\mathbf 1_{\{i\}},\qquad
  Qf=\sum_{i\in E} f(i)\,Q\mathbf 1_{\{i\}}.$$

The expression $M_t^{f,Qf}=f(X_t)-f(X_0)-\int_0^t(Qf)(X_s)\,ds$ is linear
in $f$. It is therefore a finite real linear combination of the tested
martingales, and hence a martingale. The converse holds because each
indicator is itself a real function on $E$. No Markov property for $X$
is presumed in this test reduction.

For the approximation statement, choose rational $a_{i,m}\to f(i)$ for
each $i\in E$ and let $f_m=\sum_i a_{i,m}\mathbf 1_{\{i\}}$. Since $E$
is finite, $f_m\to f$ uniformly, and

$$\lVert Qf_m-Qf\rVert_\infty\le
\left(\max_{i\in E}\sum_{j\in E}|Q_{ij}|\right)
\lVert f_m-f\rVert_\infty$$

when $E$ is nonempty. Thus $Qf_m\to Qf$ uniformly and both sequences are
uniformly bounded. The rational span is countable because it is the
image of the finite product $\mathbb Q^E$. If $E$ is empty, the graph
has only the zero pair. For nonempty $E$, the finite unscaled indicator
family alone cannot approximate $2\mathbf 1_{\{i\}}$ pointwise: at $i$
every value is either zero or one. This does not affect the separate
finite test proved by linearity.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Related topics

- [Bounded pointwise limits of martingale tests](martingale-problems-are-closed-under-bounded-pointwise-limits.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, Chapter 4 §3, p. 174, on passing from tests to their linear span, and Appendix §3, pp. 495–496, on bounded pointwise convergence, <https://doi.org/10.1002/9780470316658>. The finite-state specialization and rational approximants are derived above.
