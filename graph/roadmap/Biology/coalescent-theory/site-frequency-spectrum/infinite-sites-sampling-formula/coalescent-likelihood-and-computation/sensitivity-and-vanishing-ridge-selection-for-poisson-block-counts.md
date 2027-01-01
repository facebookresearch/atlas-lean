# Sensitivity and vanishing-ridge selection for Poisson block counts

Let $k\ge1$, $A\in[0,\infty)^{k\times n}$, $b\in(0,\infty)^k$, and let $D$ be a fixed real matrix with $n$ columns. For $N\in[0,\infty)^k$ and $\lambda>0$, let $\hat x_\lambda(N)$ minimize $F_N(x)+\lambda\|x\|^2/2$ on $x\in[0,\infty)^n$, where

$$
F_N(x)=\sum_{i=1}^k\bigl((Ax+b)_i-N_i\log (Ax+b)_i\bigr)+\|Dx\|^2.
$$

With Euclidean vector norms and the induced operator norm of $A$, for all $N,N'\in[0,\infty)^k$,

$$
\|\hat x_\lambda(N)-\hat x_\lambda(N')\|
\le \frac{\|A\|}{\lambda\min_i b_i}\,\|N-N'\|.
$$

In particular, the same bound holds for $D=0$, when the ridge is the only penalty.

For fixed $N$, if $F_N$ attains its minimum on the orthant, then $\hat x_\lambda(N)$ converges as $\lambda\downarrow0$ to the unique minimizer of $F_N$ of smallest Euclidean norm. Only the ridge vanishes: a fixed difference penalty remains in $F_N$. This deterministic selection does not imply statistical unbiasedness or a Lipschitz bound uniform in $\lambda$.

## Depends on

- [Well-posed nonnegative Poisson inversion with quadratic stabilization](well-posed-nonnegative-poisson-inversion-with-quadratic-stabilization.md): the constrained minimizer and the meaning of the block counts.
- [Bounded linear operator between normed spaces, and its operator norm](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Quadratic growth at a constrained minimizer](../../../../../Analysis/convex-analysis-and-variations/convex-functions/uniformly-and-strongly-convex-functions/add-sq-le-of-is-min-on.md): compare each objective at the other minimizer and add. The terms independent of the counts cancel.
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): each mean is at least $\min_i b_i$, so the logarithm changes by at most the change in the mean divided by $\min_i b_i$.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): pair the count difference with the difference of the logarithms of the means.
- [Existence and uniqueness of the nearest point](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md): project zero onto the nonempty closed convex set of minimizers of $F_N$.
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md): comparison with the nearest minimizer bounds all regularized solutions in a compact ball.
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md): every limit point as $\lambda\downarrow0$ minimizes $F_N$ and has the smallest possible norm.

## Sources

The result is derived here.
