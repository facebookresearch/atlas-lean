# Strong universal consistency of the moving-window kernel classifier

The kernel classification rule with a regular kernel is strongly universally consistent when the bandwidth $h\to0$ and $nh^d\to\infty$, with an exponential deviation bound from a distribution-dependent time on.

**Theorem (strong consistency of the kernel rule).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ have any distribution. Let $K:\mathbb R^d\to[0,\infty)$ be a regular kernel: bounded, with $K\ge b\,\mathbf 1_{S_{0,r}}$ for some $b,r>0$ on the ball $S_{0,r}$, and $\int\sup_{y\in x+S_{0,r}}K(y)\,dx<\infty$. For bandwidth $h=h_n>0$ define

$$
g_n(x)=\mathbf 1\Big\{\sum_{i=1}^n(2Y_i-1)\,K\Big(\frac{x-X_i}{h}\Big)>0\Big\}.
$$

If $h_n\to0$ and $nh_n^d\to\infty$, then there is a constant $c>0$ depending only on $K$ and $d$ such that, for every $\varepsilon>0$, there is $n_0$ depending on $\varepsilon$, on the distribution and on the bandwidth sequence with

$$
\mathbb P(L_n-L^*>\varepsilon)\le2e^{-cn\varepsilon^2}\qquad(n\ge n_0);
$$

in particular $L_n\to L^*$ almost surely for every distribution.

## Expansion

Recast $g_n$ as a plug-in rule for the kernel regression estimate $\eta_n(x)=\sum_iY_iK((x-X_i)/h)/\sum_iK((x-X_i)/h)$ (label $0$ when the denominator vanishes). Prove $\mathbb E\int|\eta_n-\eta|\,dP_X\to0$ by verifying Stone-type conditions for kernel weights; the time at which it drops below $\varepsilon/2$ depends on the distribution and bandwidths, which is why $n_0$ does. Obtain the concentration of $\int|\eta_n-\eta|\,dP_X$ around its mean by McDiarmid's inequality with a covering argument, giving the distribution-free constant $c$.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Stone's theorem on universal consistency of local averaging rules](stone-universal-consistency-theorem.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)

## Sources

- L. Devroye and A. Krzyżak, *An equivalence theorem for L1 convergence of the kernel regression estimate*, Journal of Statistical Planning and Inference 23(1) (1989), main theorem. <https://doi.org/10.1016/0378-3758(89)90040-2>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 10. <https://doi.org/10.1007/978-1-4612-0711-5>
