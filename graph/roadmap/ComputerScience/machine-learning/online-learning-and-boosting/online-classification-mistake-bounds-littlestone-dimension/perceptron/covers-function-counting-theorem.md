# Cover's function-counting theorem

A dichotomy $\{X^+, X^-\}$ of a finite set $X = \{x_1, \dots, x_N\} \subset \mathbb{R}^d$ is homogeneously linearly separable if some $w \in \mathbb{R}^d$ has $w \cdot x > 0$ for $x \in X^+$ and $w \cdot x < 0$ for $x \in X^-$; the set is in general position if every subset of at most $d$ vectors is linearly independent (Cover 1965, Section I). Cover's Function-Counting Theorem (Theorem 1) states that for $N \ge 1$ and $d \ge 1$, $N$ points in general position in $\mathbb{R}^d$ have exactly

$$C(N, d) = 2\sum_{k=0}^{d-1}\binom{N-1}{k}$$

homogeneously linearly separable dichotomies (Eq. (5)). The empty set, whose single dichotomy is vacuously separable, is excluded. The proof is by induction on $N$ and $d$, starting from $C(1, d) = 2$ (Eq. (12)), through the recursion $C(N + 1, d) = C(N, d) + C(N, d - 1)$: a dichotomy of the old points extends to the new point $x_{N+1}$ in both ways exactly when it is separable by a $w$ orthogonal to $x_{N+1}$, which reduces the count to $d - 1$ dimensions. Consequently a uniformly random dichotomy of $N$ points in general position is separable with probability $C(N, d)/2^N$, which equals $1$ for $N \le d$ and, by the symmetry $\binom{2d-1}{k} = \binom{2d-1}{2d-1-k}$, equals $1/2$ at $N = 2d$; the source calls $2d$ the separating capacity of a homogeneous linear threshold function with $d$ degrees of freedom.

## Depends on

- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): general position: every subset of at most $d$ vectors is linearly independent

## Expansion

1. Definitions: homogeneous linear threshold functions, separable dichotomies and general position.
2. The recursion $C(N + 1, d) = C(N, d) + C(N, d - 1)$ by projection onto the hyperplane orthogonal to the new point.
3. The initial values and the solution of the recursion, giving Eq. (5).
4. The separation probability $C(N, d)/2^N$, its value $1/2$ at $N = 2d$, and its limits as $d \to \infty$: $1$ when $\limsup N/d < 2$ and $0$ when $\liminf N/d > 2$ (the limits following Eq. (24) of the source, for a fixed relative gap from the separating capacity; along $N = 2d - 1$ the probability tends to $1/2$); compare the [perceptron](README.md).

- Define the homogeneous linear threshold function of a weight vector $w \in \mathbb{R}^d$ by $f_w(x) = 1$ if $w \cdot x > 0$, $f_w(x) = 0$ if $w \cdot x = 0$ and $f_w(x) = -1$ if $w \cdot x < 0$ (Cover, 1965, p. 326, Eq. (1)).
- Prove that for finite $X^+, X^- \subset \mathbb{R}^d$ and a nonzero $y \in \mathbb{R}^d$, the dichotomies $\{X^+ \cup \{y\}, X^-\}$ and $\{X^+, X^- \cup \{y\}\}$ are both homogeneously linearly separable if and only if $\{X^+, X^-\}$ is homogeneously linearly separable by some $w$ with $w \cdot y = 0$ (Cover, 1965, pp. 327–328, Lemma 1 and its proof).
- Prove that if $\{x_1, \dots, x_{N+1}\} \subset \mathbb{R}^d$ is in general position, then the orthogonal projections of $x_1, \dots, x_N$ onto the $(d-1)$-dimensional subspace orthogonal to $x_{N+1}$ are in general position in that subspace (used without proof in Cover, 1965, p. 328, proof of Theorem 3).
- Prove that a dichotomy of $\{x_1, \dots, x_N\}$ is separated by some $w$ orthogonal to $x_{N+1}$ if and only if some $\hat w$ in that subspace separates the projected family $\hat x_1, \dots, \hat x_N$ with the same indexed labels, that is, $\hat w \cdot \hat x_i > 0$ for $x_i \in X^+$ and $\hat w \cdot \hat x_i < 0$ for $x_i \in X^-$. The family keeps repetitions: two of the points may have the same projection, and contradictory labels at a common point are not separable (Cover, 1965, p. 328, proof of Theorem 3).
- Prove that if $\{x_1, \dots, x_{N+1}\}$ is in general position in $\mathbb{R}^d$, then $C(N + 1, d) = C(N, d) + C(N, d - 1)$ (Cover, 1965, p. 328, proof of Theorem 3, Eq. (10)).
- Prove that $C(1, m) = 2$ for $m \ge 1$ (stated without proof in Cover, 1965, p. 328, Eq. (12)). For $N \ge 1$ and $m \le 0$ set $C(N, m) = 0$ by convention, as Eq. (12) does for $N = 1$; no count in a nonpositive dimension is asked for.
- Prove that $C(N, d) = \sum_{k=0}^{N-1} \binom{N-1}{k}\, C(1, d - k)$ (Cover, 1965, p. 328, Eq. (11)).
- Prove that, with $P(N, d) = C(N, d)/2^N$, $P(\lfloor 2d(1 + \varepsilon) \rfloor, d) \to 0$ as $d \to \infty$ for every $\varepsilon > 0$, and $P(\lfloor 2d(1 - \varepsilon) \rfloor, d) \to 1$ as $d \to \infty$ for every $0 < \varepsilon < 1$ (used without proof in Cover, 1965, p. 331, after Eq. (24), citing Winder, Bounds on threshold gate realizability, 1963).

## Sources

- T. M. Cover, Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition, IEEE Trans. Electron. Comput. EC-14 (1965), 326–334, Theorem 1 and Eq. (5). <https://doi.org/10.1109/pgec.1965.264137>
- T. M. Cover, Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition, IEEE Trans. Electron. Comput. EC-14 (1965), 326–334; read in the author-hosted copy <https://isl.stanford.edu/~cover/papers/paper2.pdf> (scan of the published article, SHA-256 5b4e859e05be369af9c1936c3e7bfb32e150b47c062a6e6814152ffc9bb7d0ba). The step locators follow its printed pages.
