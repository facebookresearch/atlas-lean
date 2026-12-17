# Gaussian-process posterior mean with independent observation noise

Let $X$ be a set and let $f=(f(u))_{u\in X}$ be a real process whose finite vectors of values are jointly Gaussian with mean zero, allowing singular covariance matrices. Write $k(u,v)=\mathbb{E}[f(u)f(v)]$ for its covariance function. Fix a positive integer $n$, observation inputs $x_1,\ldots,x_n\in X$, and a test input $x\in X$; the inputs need not be distinct. For $1\le i\le n$, observe $Y_i=f(x_i)+\varepsilon_i$, where the $\varepsilon_i$ are mutually independent centered Gaussian variables of common variance $\sigma^2>0$ and the noise vector is independent of $f$. Set $Y=(Y_i)_{i=1}^n$, let $K$ be the matrix with entries $K_{ij}=k(x_i,x_j)$ for $1\le i,j\le n$, and let $k_x=(k(x_i,x))_{i=1}^n$ be a column vector. With $I_n$ the identity matrix of order $n$, a continuous version of the conditional mean of the latent value $f(x)$ given $Y=y$ is, for every $y\in\mathbb{R}^n$,

$$
k_x^{\mathsf T}(K+\sigma^2 I_n)^{-1}y.
$$

The inverse is well defined because $K$ is a covariance matrix and $\sigma^2>0$.

## Depends on

None.

## Proof depends on

- [The Gaussian-process posterior](../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)

## Sources

- C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press, 2006, ISBN 0-262-18253-X, Section 2.2, Definition 2.1 and Eq. (2.13), p. 13; Eqs. (2.20)–(2.23), p. 16; Eq. (2.25), p. 17.
