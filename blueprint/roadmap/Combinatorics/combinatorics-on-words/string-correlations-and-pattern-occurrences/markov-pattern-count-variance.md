# Asymptotic variance of overlapping Markov pattern counts

Use the [stationary finite-state Markov pattern model](weighted-markov-pattern-autocorrelation.md), with a primitive matrix $P$ and pattern probability $0<p<1$. Let $K=n-m+1$ for $n\ge m$. For a positive shift $j$, define

$$
\gamma_j=\begin{cases}
p(a_j-p),&1\le j<m,\\
p^2\,[(P-\Pi)^{j-m+1}]_{h_m,h_1}/\pi_{h_1},&j\ge m,
\end{cases}
$$

where $a_j$ is the coefficient of $z^j$ in $A_H(z)$ and $\Pi$ has rows $\pi$. Then

$$
\operatorname{Var} O_n=Kp(1-p)+2\sum_{j=1}^{K-1}(K-j)\gamma_j
                     =nc_1+c_2+O(\eta^n)
$$

for some $0<\eta<1$, with $c_1=p(1-p)+2\sum_{j\ge1}\gamma_j$ and $c_2=-(m-1)c_1-2\sum_{j\ge1}j\gamma_j$. The sums converge absolutely. In particular $c_1=p\bigl(2A_H(1)-1-(2m-1)p+2pF_H(1)\bigr)$. In an independent-letter text the covariances vanish for $j\ge m$, and the affine formula is exact for $n\ge2m-1$, as in the [exact Bernoulli variance](pattern-occurrence-moments/variance-occurrences-bernoulli.md). The [exact expectation](pattern-occurrence-moments/expected-occurrences-markov.md) is a separate result.

## Depends on

- [Generating functions for overlapping Markov pattern counts](markov-pattern-count-generating-functions.md): the model and the resolvent $F_H$.

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md): the gap between $1$ and the modulus of every other eigenvalue gives geometric convergence of $P^k$ to $\Pi$.

## Proof

Write $O_n$ as the sum of the $K$ match indicators. Their means are $p$ and the joint probability for indicators $j$ apart is $p$ times the conditional probability of the second copy. Subtracting $p^2$ gives $\gamma_j$. There are $K-j$ pairs at shift $j$, giving the finite variance identity. Extending the two sums in its affine expansion to infinity changes the answer by $2\sum_{j\ge K}(j-K)\gamma_j$, bounded geometrically because $P$ is primitive. Replacing $K$ by $n-(m-1)$ gives the displayed intercept. For the slope, sum the overlap weights and use $\sum_{k\ge1} (P-\Pi)^k=(P-\Pi)(I-(P-\Pi))^{-1}$.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(i), equations (14)–(19), <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)). The intercept here is derived from the exact covariance sum rather than transcribing the sign of the $E_2$ term in the printed formula (16).
