# Fourier entropy of a Boolean function

Let $n \in \mathbb{N}$ and $f : \{-1, 1\}^n \to \{-1, 1\}$. Since $f(x)^2 = 1$ at every point of
the cube, the squared Fourier coefficients $\hat f(S)^2$, for $S \subseteq \{0, \dots, n-1\}$,
sum to $1$, so they form a probability mass function on the subsets of the coordinates, the
spectral sample of $f$; here $\hat f(S)$ is the normalized Fourier coefficient, the uniform
average of $f \chi_S$ over the cube. The Fourier entropy, or spectral entropy, of $f$ is the
Shannon entropy in bits of this distribution:

$$H[\hat f^2] = \sum_{S \subseteq \{0, \dots, n-1\}} \hat f(S)^2 \log_2 \frac{1}{\hat f(S)^2},$$

where a term with $\hat f(S) = 0$ contributes $0$.

## Depends on

- [Boolean cube](../fourier-analysis-on-the-boolean-cube/bool-cube.md), for the domain $\{-1, 1\}^n$
- [Fourier coefficient on the Boolean cube](../fourier-analysis-on-the-boolean-cube/bool-fourier-coeff.md), for $\hat f(S)$
- [Shannon entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md), for the entropy in bits of a probability mass function on a finite set

## Proof depends on

- [Parseval's identity on the Boolean cube](../influences-and-the-noise-operator-on-the-boolean/expect-sq-eq-sum-bool-fourier-coeff-sq.md), for $\sum_S \hat f(S)^2 = \mathbb{E}_x f(x)^2 = 1$, which makes the weights a probability mass function

## Sources

- R. O'Donnell, J. Wright and Y. Zhou, "The Fourier Entropy–Influence Conjecture for certain
  classes of Boolean functions", in *Automata, Languages and Programming (ICALP 2011), Part I*,
  Springer, 2011; author version <https://www.cs.cmu.edu/~odonnell/papers/fei.pdf>: §2 (log is
  $\log_2$, and $0 \log 0$ and $0 \log \frac{1}{0}$ are read as $0$) and §2.1 (Fourier coefficients
  $\hat f(S) = \mathbb{E}[f(x) \prod_{i \in S} x_i]$ for $x$ uniform on $\{-1, 1\}^n$; by Parseval the
  weights $\hat f(S)^2$ of a Boolean-valued $f$ form a probability distribution, and $H[\hat f^2]$ is
  its binary Shannon entropy).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Definitions 1.17 and 1.18 (Fourier weights, and the spectral sample of a
  function $f : \{-1, 1\}^n \to \{-1, 1\}$).
