# Consistency and remaining nearest neighbor disagreement bounds

In the separable metric setting of nearest neighbor voting, $D_{n,k}$ compares the vote to the Bayes decision, while $R_{n,k}$ compares it to the test label. The remaining questions concern consistency and the finite-sample bounds for disagreement.

## Expansion

- State Theorem 1 assuming that for each bounded measurable real function its closed-ball averages tend to its value almost everywhere as the radius decreases to zero: for $k_n\to\infty$ and $k_n/n\to0$, require $\Pr_n(R_{n,k_n}-R^*>\varepsilon)\to0$ for every $\varepsilon>0$, and with $k_n/\log n\to\infty$ also $R_{n,k_n}\to R^*$ almost surely.
- Separate the augmented-ball decomposition and the radius and vote estimates (Lemmas 7 to 9) from the boundary limit away from Bayes ties (Corollary 13 and Lemmas 14 and 15).
- Define the high-error region of §2.4 and state the two smoothness inclusions of Lemmas 18 and 19, preserving the strict exclusion of ties in the latter.
- Treat the printed $L(k/(2n))^\alpha$ band of Theorem 3 separately from the $L(2k/n)^\alpha$ term in §C.3: adding a confidence qualifier alone does not justify the printed band.
- Check the lower bounds of Theorems 3 and 6 for small $k$.
- Even for admissible probability levels, resolve the lower endpoint in Lemma 12: when the neighbor radius equals $r_{k/n}(x)>0$, §2.4 tests closed balls only from this radius up, whereas Lemma 26 needs smaller radii to control the open ball in Lemma 25.
- State the finite-sample bound from §C.3 for $k\ge16\ln(2/\delta)$ and check when the prescription in Theorem 4(a) meets this condition and gives a valid count.
- Separate the pointwise and integrated estimates of Lemmas 20 and 21 and check their probability levels, including $2k/n>1$, as well as the out-of-range levels in Theorems 5 and 6.
- Reconcile the nonnegative parameters in Theorem 4 with the positive $\alpha,L,C$ in the definitions.
- Identify a separate source and precise distribution class for the Euclidean minimax comparison after Theorem 4(b).

## Remarks

The source's claims beyond the statement above. Theorem 3 (p. 6) prints this upper bound for $(\alpha,L)$-smooth $\eta$, $\delta>0$ and $k\ge16\ln(2/\delta)$ without specifying a training-sample confidence level:

$$
D_{n,k}\le\delta+\mu\left\{x:\left|\eta(x)-\tfrac12\right|\le
\sqrt{\frac{\ln(2/\delta)}{k}}+L\left(\frac{k}{2n}\right)^\alpha\right\}.
$$

For smooth regression with the $\beta$-margin condition, Theorem 4(a) (p. 6) gives the following prescription for $0<\delta<1$, with constants depending only on $\alpha,\beta,L,C$:

$$
k=k_0 n^{2\alpha/(2\alpha+1)}(\log(1/\delta))^{1/(2\alpha+1)},
$$

$$
\Pr_n\!\left(D_{n,k}\le\delta+C_0\left(\frac{\log(1/\delta)}{n}\right)^{\alpha\beta/(2\alpha+1)}\right)\ge1-\delta.
$$

The proof in §C.3 (p. 15) uses $\ln(2/\delta)$ and the bias term $L(2k/n)^\alpha$. Theorem 5 (p. 7) specifies its radius formula for all $1\le k<n$ and $0<\delta<1$, while §2.3 defines radii only at probability levels in $[0,1]$.

The lower bounds in Theorems 3 and 6 (pp. 6, 8) claim, respectively for smooth regression with any valid vote count and for general regression with $1\le k<n$,

$$
\mathbb E_n D_{n,k}\ge c_0\,\mu\left\{x:0<\left|\eta(x)-\tfrac12\right|\le
\frac1{\sqrt{k}}-L\left(\frac{2k}{n}\right)^\alpha\right\},
$$

$$
\mathbb E_n D_{n,k}\ge c_0\,\mu(\mathcal E_{n,k}),
$$

with an absolute positive constant in each. In §2.4, $\mathcal E_{n,k}$ tests support points with $\eta(x)\ne1/2$ at all radii between $r_{k/n}(x)$ and $r_{(k+\sqrt{k}+1)/n}(x)$ inclusive. For $\eta(x)>1/2$ every closed-ball average must be at most $1/2+1/\sqrt{k}$; for $\eta(x)<1/2$ every such average must be at least $1/2-1/\sqrt{k}$.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Regression smoothness in the mass of a ball](regression-smoothness-in-ball-mass.md)
- [Binary margin condition including Bayes ties](binary-margin-including-bayes-ties.md)
- [Effective boundary for nearest neighbor voting](effective-boundary-for-nearest-neighbor-voting.md)
- [An effective boundary bound for nearest neighbor disagreement](effective-boundary-disagreement-bound.md)
- [Expected excess risk rate for nearest neighbor voting](nearest-neighbor-expected-excess-risk-rate.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Regression averages on augmented nearest neighbor balls](augmented-nearest-neighbor-ball-average.md)
- [Conditional sampling inside an augmented nearest neighbor ball](conditional-sampling-in-an-augmented-ball.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Continuity from above of a finite measure, real-valued form](../../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §§2.1 to 2.4, (2), (3) and Theorems 1, 3 to 6, pp. 4–8; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §§A and B, Lemmas 7 to 12, Corollary 13 and Lemmas 14 to 17, pp. 10–14, and §§C.2 and C.3, Lemmas 18 to 21, pp. 15–17; for the endpoint question, §A.3, Lemma 12, p. 13, and §D, Lemmas 25 and 26, pp. 18–19.
