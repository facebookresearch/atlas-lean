# Consistency of split-sample K-LPE and optimality of anomaly tests

Let $P_0$ be the nominal law with density $f_0$ on $[0,1]^d$, $d\ge 1$, and let $f_1$
be a known mixing density on this cube. The test point $\eta$ has density
$(1-\pi)f_0+\pi f_1$, with $\pi=0$ under the null and $0<\pi\le 1$ otherwise.
At false-alarm level $0<\alpha<1$, the question is how the nearest-neighbor tests
compare with thresholding the population likelihood-ratio p-value $p(\eta)$.

## Expansion

- Determine when $p(\eta)\le\alpha$ has nominal probability $\alpha$ and maximizes power against every alternative among tests with false-alarm probability at most $\alpha$, distinguishing atomlessness of the ratio under $P_0$ from the open-ball condition.
- Treat randomization at ties and, for uniform $f_1$, relate $\{p\ge\alpha\}$ to a minimum-volume nominal region of mass $1-\alpha$.
- For uniform $f_1$, settle almost sure convergence to $p(\eta)$ at fixed interior points for the split score, specifying integer ranks and accounting for boundary effects and the normalization of the sum.
- For uniform $f_1$, full nominal support and $\eta$ independent of training, determine when rejecting at split scores at most $\alpha$ gives limiting size $\alpha$ and limiting power equal to that of the population test for each $0<\pi\le 1$.

## Remarks

The source's claims beyond the statement above. Zhao and Saligrama (Definition 1 and
Theorem 1, pp. 4–5) claim that under their open-ball condition the nominal p-value
is uniform on $[0,1]$ and the population test is uniformly most powerful.
They discuss density level sets for uniform mixing on p. 4.

Theorem 2 concerns the split score, not the K-LPE test of §2. For $n=2m+1$
independent observations of law $P_0$ in blocks $S_1$ and $S_2$ of sizes $m+1$
and $m$, respectively, it claims (p. 5) that for each fixed $\eta\in[0,1]^d$
and a suitable neighbor rank $K$,
$|\widehat p_K^{\mathrm{split}}(\eta)-p(\eta)|\to 0$ almost surely as $n\to\infty$.
The paper assumes $f_0\ge\beta>0$ on its support and a fixed matrix $M$ with
$\nabla^2 f_0(x)\preceq M$ everywhere and largest eigenvalue at most $\lambda_M$.
The argument considers uniform $f_1$ and Euclidean distances (pp. 5, 7).
Lemmas 3 and 4 (pp. 5–6) give the density-dependent choice

$$
K=(1-2m^{-1/6})m^{2/5}(f_0(\eta)-\Delta_1),\qquad
\Delta_1=\frac{\lambda_M m^{-6/(5d)}}{2\pi e(d+2)},
$$

where $\pi$ in $\Delta_1$ is the circle constant. Lemma 5 (p. 7) instead uses
$K=c m^{2/5}$ with a positive constant $c$ for concentration around the expectation
over $S_1$. Neither formula specifies integer rounding. Section 3 (p. 4) presents
asymptotic optimality as the intended consequence of consistency.

## Depends on

- [Likelihood-ratio p-value for anomaly detection](anomaly-likelihood-ratio-p-value.md)
- [Population p-value test for mixture alternatives](mixture-anomaly-test.md)
- [K-LPE anomaly score](k-lpe-score.md)
- [K-LPE anomaly test](k-lpe-test.md)
- [Split-sample K-LPE score](split-sample-k-lpe-score.md)

## Proof depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md)
- [McDiarmid's inequality, lower tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-integral-sub-ge-le-of-bound.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and Theorem 1, pp. 4–5, Theorem 2, p. 5, and Lemmas 3–5, pp. 5–7.
