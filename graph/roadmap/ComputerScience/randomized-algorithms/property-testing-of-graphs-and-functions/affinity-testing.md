# Four-query affinity test

Let $n \in \mathbb{N}$ ($n = 0$ included). Write points of the
[Boolean cube](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/bool-cube.md)
as $x = (x_1, \dots, x_n) \in \{-1, 1\}^n$, and let $xy$ be their
[coordinatewise product](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/cube-mul.md),
$(xy)_i = x_i y_i$. For a set $S$ of coordinates, the
[Fourier character](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/cube-chi.md)
is $\chi_S(x) = \prod_{i \in S} x_i$ (so $\chi_\emptyset = 1$). For $f : \{-1, 1\}^n \to \mathbb{R}$, the
[Fourier coefficient](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/bool-fourier-coeff.md)
is $\hat f(S) = \mathbb{E}_x[f(x) \chi_S(x)]$, and for $g : \{-1, 1\}^n \to \mathbb{R}$ the
[relative Hamming distance](../../../TheoryOfComputation/computational-complexity/pcp-and-inapproximability/property-testing-linearity-and-dictator-tests/blum-luby-rubinfeld-linearity-test/bool-dist.md)
is $\mathrm{dist}(f, g) = \Pr_x[f(x) \ne g(x)]$, with $x$ uniform on $\{-1, 1\}^n$ in both.

The four-query affinity test draws $x, y, z$ uniformly and independently from $\{-1, 1\}^n$ and accepts when
$f(x) f(y) f(z) = f((xy)z)$. Its
[acceptance probability](../property-testing-of-graphs-and-boolean-functions/affinity-accept-prob.md)
$\mathrm{Acc}(f)$ is the probability of that event. A *signed character* is a function
$x \mapsto s\, \chi_S(x)$ for a set $S$ of coordinates and a sign $s \in \{1, -1\}$.

Let $f : \{-1, 1\}^n \to \mathbb{R}$ take only the values $1$ and $-1$. Then:

1. $f(x) f(y) f(z) = f((xy)z)$ for all $x, y, z \in \{-1, 1\}^n$ if and only if $f$ is a signed character.
2. The acceptance probability is

    $$\mathrm{Acc}(f) = \frac12 + \frac12 \sum_{S} \hat f(S)^4,$$

    the sum running over all sets $S$ of coordinates.
3. If $f$ is a signed character, then $\mathrm{Acc}(f) = 1$.
4. For every real number $\varepsilon$, if $\mathrm{Acc}(f) \ge 1 - \varepsilon$, then there is a signed character $g$ with
   $\mathrm{dist}(f, g) \le \varepsilon$.

Under the encoding of a bit $b \in \mathbb{F}_2$ as the sign $(-1)^b$, the coordinatewise product is addition in
$\mathbb{F}_2^n$ and the signed characters are the affine functions $x \mapsto a \cdot x + b$ from $\mathbb{F}_2^n$ to
$\mathbb{F}_2$. In this form, item 1 is the source's Exercise 1.29(a), and items 3 and 4 answer its Exercise 1.29(c),
which asks for a four-query test, all of whose queries are uniformly distributed, such that acceptance probability
$1 - \varepsilon$ implies $\varepsilon$-closeness to an affine function.

## Remarks

The source's claims beyond the statement above. For every $f : \mathbb{F}_2^n \to \mathbb{R}$ and independent uniform
$x, y, z \in \mathbb{F}_2^n$, the mean of $f(x) f(y) f(z) f(x + y + z)$ is $\sum_S \hat f(S)^4$ (O'Donnell,
Exercise 1.29(b), p. 38).

## Sources

- Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014 (arXiv:2105.10386v1),
  Section 1.7, Exercise 1.29(a), (b) and (c), p. 38.
- M. Blum, M. Luby and R. Rubinfeld, "Self-Testing/Correcting with Applications to Numerical Problems", Journal of
  Computer and System Sciences 47(3), 1993 (not read; unverified).
