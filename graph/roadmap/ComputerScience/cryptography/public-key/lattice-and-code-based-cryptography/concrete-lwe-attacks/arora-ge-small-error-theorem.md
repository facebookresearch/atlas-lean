# Subexponential learning with small rounded Gaussian errors

Fix a constant $0<\varepsilon<1/2$. Let $n$ tend to infinity and let $q=q(n)$ be prime and polynomially bounded in $n$. Set $\sigma=\alpha q=n^\varepsilon$, and suppose $(\sigma\log n)^2=o(q)$.

There is a single algorithm $A$ such that, for every unknown vector $u\in\mathbb F_q^n$, $A$ outputs $u$ with probability $1-o(1)$ in time $2^{\widetilde O(n^{2\varepsilon})}$ given independent samples from the Arora–Ge law for $u$. Each sample is a uniform $a\in\mathbb F_q^n$ paired with $a\cdot u+\eta$, where $\eta$ is independent rounded Gaussian error of standard deviation $\sigma$ **before** rounding and reduction modulo $q$. The algorithm is independent of $u$; the probability is over the samples and any randomness of $A$. The tilde suppresses logarithmic factors in the exponent. This is the positive-$\varepsilon$ regime of Arora and Ge's theorem; it does not include noise of width $\sqrt n$.

## Proof sketch

Arora and Ge compare two sampling laws, one with bounded errors and one without conditioning. For the bounded law the key conclusion concerns only the degree-one coordinates of a linearized system: all solutions agree there with high probability. The proof does not require uniqueness of the higher-degree coordinates. For the original law the comparison has to hold for the **whole sample**, not just a single draw. The count of monomials bounds the dimension of the linear algebra in the running-time estimate.

## Depends on

- [The Arora–Ge rounded-error sample law](arora-ge-sample-law.md)

## Proof depends on

- [Degree-one agreement in the bounded-error model](arora-ge-bounded-error-agreement.md)
- [Comparison of bounded and unconditioned samples](arora-ge-sample-comparison.md)

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” *ICALP 2011*, LNCS 6755, pp. 403–415 ([DOI](https://doi.org/10.1007/978-3-642-22006-7_34)); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), introduction and §3, Theorems 3.1 and 3.3, pp. 7–9. The modulus condition here takes the asymptotically separated case of the paper's $q\gg(\alpha q\log n)^2$.
- M. Albrecht et al., [*Homomorphic Encryption Standard*](https://homomorphicencryption.org/wp-content/uploads/2018/11/HomomorphicEncryptionStandardv1.1.pdf), November 21, 2018, §2.1.3, p. 22, for the distinction between the bounded-error asymptotics and concrete parameter estimates.
