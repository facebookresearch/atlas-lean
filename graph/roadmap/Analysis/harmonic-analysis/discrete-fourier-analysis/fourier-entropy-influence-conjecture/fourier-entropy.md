# Fourier entropy of a Boolean function

Let $n \in \mathbb{N}$ and $f : \{-1, 1\}^n \to \{-1, 1\}$. For each set of coordinates
$S \subseteq \{0, \dots, n-1\}$, write $\hat f(S)$ for the uniform average of
$f(x) \prod_{i \in S} x_i$ over the cube. The weights $\hat f(S)^2$ sum to $1$ and give
the probability mass function of the spectral sample of $f$. The Fourier entropy, also called
spectral entropy, is the Shannon entropy in bits of this distribution:

$$H[\hat f^2] = \sum_{S \subseteq \{0, \dots, n-1\}} \hat f(S)^2 \log_2 \frac{1}{\hat f(S)^2},$$

where a term with $\hat f(S) = 0$ contributes $0$.

## Sources

- R. O'Donnell, J. Wright and Y. Zhou, "The Fourier Entropy–Influence Conjecture for certain
  classes of Boolean functions", in *Automata, Languages and Programming (ICALP 2011), Part I*,
  Springer, 2011; author version <https://www.cs.cmu.edu/~odonnell/papers/fei.pdf>, §§2 and 2.1
  (not read; unverified).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Definitions 1.17 and 1.18 (not read; unverified).
