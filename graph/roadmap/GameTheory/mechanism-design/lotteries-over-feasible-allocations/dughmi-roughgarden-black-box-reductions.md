# Dughmi–Roughgarden: black-box reductions for truthful approximation

Every welfare-maximization problem that can be encoded as a binary packing problem of polynomial dimension and admits a fully polynomial-time approximation scheme also admits a truthful-in-expectation randomized mechanism that is a fully polynomial-time approximation scheme, obtained by perturbing the problem instead of the bids.

**Theorem (Dughmi and Roughgarden, 2014).** A binary packing problem has instances $(S,v)$, where $S\subseteq\{0,1\}^d$ is a feasible set, given by a description (possibly implicit), that is downward closed ($x\in S$ and $y\le x$ coordinatewise imply $y\in S$), and $v\in\mathbb R^d_{\ge0}$; the goal is to maximize $v^\top x$ over $x\in S$. It has polynomial dimension if $d$ is polynomial in the description length of $S$. In the welfare-maximization version there are $n$ players, player $i$ privately holds utilities $u_{ij}\ge0$, values outcome $x\in S$ at $\sum_ju_{ij}x_j$, and $v_j=\sum_iu_{ij}$. A randomized mechanism is truthful in expectation if every player maximizes expected utility (value minus payment, over the mechanism's coins) by reporting truthfully, whatever the others report. Suppose such a problem of polynomial dimension admits an FPTAS: an algorithm that, given an instance and $\varepsilon>0$, returns a feasible solution of value at least $(1-\varepsilon)$ times the optimum in time polynomial in the input size and $1/\varepsilon$. Then it admits a truthful-in-expectation mechanism that, for every supplied rational $\varepsilon\in(0,1)$, outputs a feasible solution whose expected welfare is at least $(1-\varepsilon)$ times the maximum, runs in expected time polynomial in the input size and $1/\varepsilon$, and is individually rational in expectation with nonnegative expected payments. The FPTAS is used only as a black box. Utilities and $\varepsilon$ are rational numbers given in binary, and input size refers to this encoding. The perturbation below draws continuous uniform random variables; the statement is in the idealized model in which the mechanism can draw independent uniform reals and evaluate the perturbed objective exactly, which is the model of the argument sketched below. The source's treatment of finite precision for sampling and for passing perturbed coefficients to the black box is not restated here.

## Expansion

Discard coordinates $i$ with $e_i\notin S$, and fix $\varepsilon\in(0,1)$, so that the probabilities below are nonnegative. The random singleton scheme draws $\delta_i$ independently and uniformly from $[0,\varepsilon/d]$, depending only on $d$ and $\varepsilon$ and never on the reports. Given $x\in S$, its distribution $D_x$ outputs $x$ with probability $1-\varepsilon$, the singleton $e_j$ with probability $(\sum_i\delta_ix_i)/d$ for each $j$, and the empty solution otherwise. Its mean is $P^\top x=(1-\varepsilon)x+(\sum_i\delta_ix_i)\mathbf 1/d$, so maximizing $v^\top P^\top x$ over $x\in S$ is the same as maximizing $(Pv)^\top x$, with perturbed coefficients $(Pv)_i=(1-\varepsilon)v_i+\delta_i\sum_jv_j/d$. The mechanism draws the $\delta_i$, computes an exact maximizer $x^*$ of the perturbed objective and outputs a sample of $D_{x^*}$. For fixed $\delta$ the range $\{D_x:x\in S\}$ does not depend on the reports, and the output maximizes expected welfare over this range, so the rule is maximal in distributional range. A distribution over such rules is again maximal in distributional range, which gives truthfulness in expectation. The payments are sampled as $\sum_{i'\ne i}u_{i'}\cdot x_{-i}-\sum_{i'\ne i}u_{i'}\cdot x$ with $x\sim A(u)$ and $x_{-i}\sim A(u_{-i},0)$, unbiased estimates of the VCG-style payments, computable with black-box calls. The approximation follows from $(1-\varepsilon)v^\top x\le(Pv)^\top x\le v^\top x+\varepsilon\max_iv_i$. For the running time, an FPTAS yields an exact pseudopolynomial algorithm and hence, by Beier–Vöcking and Röglin–Teng, an exact algorithm with polynomial smoothed complexity. The perturbed coefficients are independent with densities at most $d^2/(\varepsilon v_{\max})$, so its expected running time is polynomial in the input size and $1/\varepsilon$; the bound is on expected, not worst-case, time.

Key unstated prerequisites needed before this node is ready for formalization:

- maximal-in-distributional-range allocation rules and their VCG-style payments
- smoothed complexity of binary optimization and the conversion of a pseudopolynomial algorithm into one with polynomial smoothed running time
- encoding of feasible sets of polynomial dimension and the black-box access model

## Depends on

- [Maximal in distributional range](../dsic-characterizations/is-maximal-in-distributional-range.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)

## Proof depends on

- [Maximal in distributional range](../dsic-characterizations/is-maximal-in-distributional-range.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [MIDR randomized mechanisms are truthful in expectation](../dsic-characterizations/is-truthful-in-expectation-of-payments.md)

## Sources

- Shaddin Dughmi and Tim Roughgarden, "Black-box randomized reductions in algorithmic mechanism design", SIAM Journal on Computing 43(1), 2014, pp. 312–336, [https://doi.org/10.1137/110843654](https://doi.org/10.1137/110843654) (Section 2 with Proposition 2.2, Lemma 2.3 and Proposition 2.4; Section 3 with Algorithm 1 and Theorem 3.1; Section 4 with Lemma 4.1 and Theorem 4.2).
