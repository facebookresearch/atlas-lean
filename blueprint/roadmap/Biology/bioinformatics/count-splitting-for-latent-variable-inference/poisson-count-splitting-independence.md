# Poisson count splitting gives independent training and test counts

Let $I$ be a finite set of entries (for example, the cells and genes of a count matrix). Fix $\epsilon\in[0,1]$ and a rate $\Lambda_i\ge 0$ for each $i\in I$. Independently for each entry, draw $X_i\sim\operatorname{Poisson}(\Lambda_i)$, draw $A_i\mid X_i\sim\operatorname{Binomial}(X_i,\epsilon)$, and set $B_i=X_i-A_i$. This is the [Poisson–binomial split](poisson-binomial-split.md) at each entry. The joint law of the training array $A=(A_i)_{i\in I}$ and test array $B=(B_i)_{i\in I}$ is

$$\left(\bigotimes_{i\in I}\operatorname{Poisson}(\epsilon\Lambda_i)\right)\otimes\left(\bigotimes_{i\in I}\operatorname{Poisson}((1-\epsilon)\Lambda_i)\right).$$

In particular the arrays are independent, and the entries within each array are independent. This includes zero rates and both endpoint values of $\epsilon$.

## Proof idea

For one entry, the event $(A,B)=(a,b)$ forces the total to be $a+b$. Multiplying the [Poisson mass](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md) at $a+b$ by the [binomial mass](../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md) at $a$ gives

$$e^{-\Lambda}\frac{\Lambda^{a+b}}{(a+b)!}\binom{a+b}{a}\epsilon^a(1-\epsilon)^b=\left[e^{-\epsilon\Lambda}\frac{(\epsilon\Lambda)^a}{a!}\right]\left[e^{-(1-\epsilon)\Lambda}\frac{((1-\epsilon)\Lambda)^b}{b!}\right].$$

The joint array law follows by multiplying over the independently sampled entries and grouping the factors belonging to each array.

## Statistical context

Because the test array is independent of the training array, a latent variable estimated from the training array alone can be treated as fixed when conditioning on that array. This independence does not itself calibrate a test: the finite-sample behavior of the Wald tests in the source is studied by simulation. When $0<\epsilon<1$ and $\Lambda_i>0$, the test mean satisfies $\log\mathbb E B_i=\log(1-\epsilon)+\log\Lambda_i$, a constant intercept shift in a log-linear mean model. The forward product law does not assert the converse characterization of Poisson counts.

## Sources

- A. Neufeld, L. L. Gao, J. Popp, A. Battle, and D. Witten, "Inference after latent variable estimation for single-cell RNA sequencing data", *Biostatistics* 25(1), §4.1, Algorithm 1 and Proposition 1 (count splitting), §4.2 (testing), and §5 (simulations), <https://doi.org/10.1093/biostatistics/kxac047>.
