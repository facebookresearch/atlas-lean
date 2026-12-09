# Local limits for overlapping pattern counts under a lattice condition

Use the [stationary finite-state Markov pattern model](weighted-markov-pattern-autocorrelation.md) with primitive transition matrix and $p=\Pr(H)>0$. For $n\ge m$, write $K=n-m+1$. Use states consisting of feasible suffixes of length $\ell=\max(1,m-1)$, and give each transition the weight $w\in\{0,1\}$ of whether the appended letter completes $H$. For $m=1$, a stationary predecessor can be used as the initial state. There are $K$ transitions being counted, not $n$ when $m>1$. Let $B(t)$ be the matrix obtained by multiplying each transition probability by $e^{tw}$; then the moment generating function is $\mu B(t)^K\mathbf 1$ for the stationary initial suffix law $\mu$.

Let $c_1>0$ be the [asymptotic variance slope](markov-pattern-count-variance.md). Assume the strong lattice condition $\operatorname{spr} B(i\theta)<1$ for every $0<|\theta|\le\pi$, where $\operatorname{spr}$ denotes spectral radius. Uniformly for integers $r$ with $|r-Kp|\le C\sqrt K$ for any fixed $C$, one has

$$
\Pr(O_n=r)=\frac{\exp\bigl(-(r-Kp)^2/(2Kc_1)\bigr)}{\sqrt{2\pi Kc_1}}
           \bigl(1+O(K^{-1/2})\bigr).
$$

In the independent-letter model on at least two letters with all probabilities positive, the lattice condition holds. In a general primitive Markov text it need not hold. For example, take $H=00$ and transition rows $(1/2,1/2)$ and $(1,0)$, starting in stationarity. For odd $n$, the count is even exactly when the two endpoint letters agree, since every transition except $00$ flips the letter. The limiting probability of an even count is $(2/3)^2+(1/3)^2=5/9$, not $1/2$.

## Depends on

- [Weighted autocorrelation of a pattern in a Markov text](weighted-markov-pattern-autocorrelation.md)
- [Asymptotic variance of overlapping Markov pattern counts](markov-pattern-count-variance.md): the slope $c_1$.

## Proof depends on

- [Exact mean in a stationary Markov text](pattern-occurrence-moments/expected-occurrences-markov.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md): the simple dominant eigenvalue and the spectral gap.
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md): the independent-letter case.

## Proof

The suffix transition matrix at $t=0$ is primitive: after enough appended letters any feasible suffix can follow any other, by primitivity of $P$. The simple eigenvalue equal to $1$ at $t=0$ extends analytically to $\lambda(t)$ near zero. The logarithm of the dominant term of $\mu B(t)^K\mathbf 1$ is $K\log\lambda(t)$ plus an analytic term of bounded size. Its first two derivatives per transition at zero therefore equal $p$ and $c_1$. In Fourier inversion on $[-\pi,\pi]$, the strong lattice condition bounds the matrix power geometrically on compact sets away from zero. Near zero, the analytic eigenprojection and the expansion $\log\lambda(i\theta)=ip\theta-c_1\theta^2/2+O(|\theta|^3)$ give the centered Gaussian integral after scaling by $\sqrt K$. Integrating the cubic error against the Gaussian gives the uniform error stated above.

For independent letters choose $b\ne h_m$. From the suffix consisting only of $b$ there are positive-probability closed walks of the same length labeled $b^{m+\ell}$ and $Hb^\ell$. The first has zero occurrences, the second exactly one. An occurrence ending in the final $b$ padding is impossible; an earlier occurrence crossing into $H$ from the initial padding would force $H$ to have a period $d$ with its first $d$ letters all $b$, hence to be entirely $b$. If $B(i\theta)$ had an eigenvalue on the unit circle, equality in the triangle inequality for a corresponding eigenvector would force every transition to agree in phase with that eigenvalue, after the phases of its endpoints are included. The two equal-length closed walks then give $e^{i\theta}=1$. This is excluded on the stated range of nonzero $\theta$.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(iii), equation (23) and §3.3C, <https://doi.org/10.1007/PL00009244>. The point-probability statement here uses the explicit lattice condition, not primitivity alone.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, Theorem IX.14, pp. 696–697, <https://ac.cs.princeton.edu/home/AC.pdf>. The near-zero Perron term supplies the quasi-power approximation and the strict spectral bound away from zero supplies condition (82).
