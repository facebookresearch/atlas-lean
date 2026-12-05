# Martingale problems are closed under bounded pointwise limits

Let $E$ be a metric space with its Borel σ-field and $X$ an adapted, càdlàg
$E$-valued process on a probability space with filtration $(\mathcal F_t)$.
For bounded Borel functions $f,g:E\to\mathbb R$, put

$$M_t^{f,g}=f(X_t)-f(X_0)-\int_0^t g(X_u)\,du.$$

Suppose $(f_m,g_m)$ converges pointwise to $(f,g)$ and
$\sup_m(\lVert f_m\rVert_\infty+\lVert g_m\rVert_\infty)<\infty$.
If every $M^{f_m,g_m}$ is a martingale for the given filtration, then
$M^{f,g}$ is a martingale for that same filtration.

In particular, if every pair in a graph $A$ is the bounded pointwise limit
of a sequence from a countable family $\mathcal G$, testing all pairs in
$\mathcal G$ suffices for the martingale problem for $A$. If also
$\mathcal G\subseteq A$, these two martingale tests are equivalent. The
sequential closure argument itself does not require countability of the
family from which the sequences are drawn.

## Proof

First, $(u,\omega)\mapsto X_u(\omega)$ on $[0,t]\times\Omega$ is measurable
for the product of the Borel σ-field of $[0,t]$ and $\mathcal F_t$.
For $t>0$, replace $u$ by the first grid point at or above it in
$\{jt2^{-k}:0\le j\le 2^k\}$. This gives measurable maps on the product:
each is formed from a finite partition into Borel time intervals and the
measurements of $X$ at finitely many times no later than $t$. The grid
points approach $u$ from the right, so right continuity gives a pointwise
limit. Pointwise limits of measurable maps into a metric space are
Borel measurable; for example one can test the distance to each
nonempty closed set. At $t=0$, measurability follows from adaptedness.
It follows that the time integral is $\mathcal F_t$-measurable, and hence
$M^{f,g}$ is adapted. This does not require $g$ to be continuous.

Choose $C$ bounding $\lVert f_m\rVert_\infty+\lVert g_m\rVert_\infty$
for all $m$. The limit functions are Borel and are bounded by $C$ as well.
For each path, dominated convergence on $[0,t]$ gives
$\int_0^t g_m(X_u)\,du\to\int_0^t g(X_u)\,du$. Thus for every fixed $t$,
$M_t^{f_m,g_m}\to M_t^{f,g}$ pointwise. These variables, including the
limit, are bounded by $(2+t)C$ in absolute value, so dominated
convergence on the probability space also gives convergence in $L^1$.

For $s\le t$ and $B\in\mathcal F_s$, the martingale hypothesis gives
$\mathbb E[\mathbf 1_B M_t^{f_m,g_m}]=\mathbb E[\mathbf 1_B M_s^{f_m,g_m}]$.
Both sides have their stated limits by $L^1$ convergence. The resulting
event integrals characterize $M_s^{f,g}$ as a version of
$\mathbb E[M_t^{f,g}\mid\mathcal F_s]$, since $M_s^{f,g}$ is integrable and
$\mathcal F_s$-measurable. This proves the martingale property. Applying
it to one approximating sequence for each pair in $A$ gives the
countable-test consequence.

For a fixed process and filtration, the admissible pairs also form a
real linear space by linearity of $M^{f,g}$ and of conditional
expectation. Thus the tests extend to the smallest set containing the
linear span of the tested pairs and closed under bounded pointwise
limits of sequences. This is not a claim about arbitrary nets or about
the weak-star closure.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Dominated convergence for the nonnegative integral](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Conditional expectation preserves integrals over the conditioning σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, Chapter 4 §3, pp. 173–174 (especially the discussion before Proposition 3.1), and Appendix §3, pp. 495–496, <https://doi.org/10.1002/9780470316658>.
