# Supported risk sum and missing arm mass

A finite observed table gives two numbers for each assignment: the contribution to its standardized risk from strata where it occurs, and the population mass of the strata where it never occurs. The second number is not a risk estimate.

Let $S$ be a finite set of pre-treatment strata. The input is a joint probability mass table $p_{xty}$ for $x\in S$ and $t,y\in\{0,1\}$: its entries are nonnegative reals summing to one. Put $a_{xt}=p_{xt0}+p_{xt1}$ and $w_x=a_{x0}+a_{x1}$. For each arm $t$, define the **supported risk sum** $K_t$ and **missing arm mass** $M_t$ by

$$
K_t=\sum_{x:\,a_{xt}>0}w_x\frac{p_{xt1}}{a_{xt}},\qquad M_t=\sum_{x:\,a_{xt}=0}w_x.
$$

These are functions of the observed law alone. In particular $K_t$ is *not* divided by $1-M_t$: the target population has not been restricted to the supported strata.

## Computing the pair

Start both accumulators at zero and visit each stratum once. If its arm mass is positive, add its conditional outcome risk times its **population** weight to $K_t$. Otherwise add its weight to $M_t$ and do not evaluate a ratio. After any prefix the two registers equal the defining sums over that prefix, so the output is independent of the traversal order. A stratum absent from the population adds zero to both registers. An arm seen everywhere on the population support has $M_t=0$; an arm never seen has $(K_t,M_t)=(0,1)$.

On nonnegative integer counts for both outcomes and both arms, divide by the positive grand total to obtain a rational mass table. Arithmetic and zero tests can then be exact. Treating the resulting table as an example law is different from inferring a structural zero from a finite sample. Direct standardization is the full-support case; setting a missing cell's risk to zero would instead choose one counterfactual completion.

## Expansion

Statement prerequisites:

- [Marginal of the first coordinate of a finite joint law](../../distributions/discrete/marginals-of-a-finite-joint-probability-mass-fun/to-real-map-fst-apply.md)

Proof prerequisites:

None. This is a definition by finite sums.

## Sources

- S. Khan, M. Saveski and J. Ugander, [*Off-policy Evaluation Beyond Overlap*](https://proceedings.mlr.press/v235/khan24b.html), ICML 2024, §§3–4, equation (1) and the “Boundedness assumptions” paragraph containing equation (2). Specialize their action-specific overlap split to an intervention assigning a fixed arm to everyone, binary response, and finitely many covariate values. The weight of the unsupported part is then $M_t$.
- P. Ding, [*A First Course in Causal Inference*, public lecture notes](https://arxiv.org/pdf/2305.18793v1), Chapter 10, Theorem 10.1 and the discrete-covariate formulas immediately following it, for the common population weights under overlap.
