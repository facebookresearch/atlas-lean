# Scott-Nowak Neyman-Pearson empirical risk minimization guarantees

Constrained empirical risk minimization learns classifiers whose false-alarm rate is near a target level and whose miss rate is near the best achievable at that level, at VC-type rates.

**Theorem (Scott–Nowak).** Let $X\mid Y=0\sim P_0$ and $X\mid Y=1\sim P_1$ on $\mathcal X$, and for a classifier $h:\mathcal X\to\{0,1\}$ let $R_0(h)=P_0(h(X)=1)$ (false alarm) and $R_1(h)=P_1(h(X)=0)$ (miss). Fix $\alpha\in(0,1)$ and a class $\mathcal H$ of VC dimension $V<\infty$ that contains the never-positive classifier $h\equiv0$, so the feasible sets below are nonempty. Take independent samples of sizes $n_0,n_1\ge1$ from $P_0,P_1$, and tolerances $\epsilon_0,\epsilon_1>0$ such that, with probability at least $1-\delta/2$ each,

$$
\sup_{h\in\mathcal H}|\hat R_i(h)-R_i(h)|\le\epsilon_i/2\qquad(i=0,1),
$$

(for VC classes one may take $\epsilon_i$ of order $\sqrt{(V\log n_i+\log(1/\delta))/n_i}$ as in the source). Let $\hat h$ minimize $\hat R_1$ over $\{h\in\mathcal H:\hat R_0(h)\le\alpha+\epsilon_0/2\}$. Then with probability at least $1-\delta$,

$$
R_0(\hat h)\le\alpha+\epsilon_0\quad\text{and}\quad R_1(\hat h)-\inf\{R_1(h):h\in\mathcal H,\ R_0(h)\le\alpha\}\le\epsilon_1.
$$

A structural risk minimization version over a nested sequence of classes is Neyman–Pearson consistent when the approximation error vanishes.

## Expansion

On the event where both uniform deviations hold, every $h$ with $R_0(h)\le\alpha$ satisfies $\hat R_0(h)\le\alpha+\epsilon_0/2$, so it is feasible for the empirical problem; the selected $\hat h$ then has $R_0(\hat h)\le\hat R_0(\hat h)+\epsilon_0/2\le\alpha+\epsilon_0$ and $R_1(\hat h)\le\hat R_1(\hat h)+\epsilon_1/2\le\hat R_1(h)+\epsilon_1/2\le R_1(h)+\epsilon_1$ for every such $h$. Including $h\equiv0$ guarantees the empirical feasible set is never empty. Extend to SRM with a union bound over class indices.

## Depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Proof depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- C. Scott and R. Nowak, *A Neyman-Pearson approach to statistical learning*, IEEE Transactions on Information Theory 51(11) (2005), Sections III–IV. <https://doi.org/10.1109/TIT.2005.856955>
