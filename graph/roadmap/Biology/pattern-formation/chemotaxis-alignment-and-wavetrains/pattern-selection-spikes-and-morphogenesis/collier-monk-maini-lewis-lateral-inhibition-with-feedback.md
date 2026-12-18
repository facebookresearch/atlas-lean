# Collier-Monk-Maini-Lewis theorem on Delta-Notch lateral inhibition with feedback producing fine-grained patterns

In the Delta–Notch lateral inhibition model on a ring of cells, the Fourier mode with averaging multiplier $q$ is unstable exactly when $1 + q\,f'(d^*)\lvert g'(n^*)\rvert < 0$; the homogeneous state is unstable exactly when $f'(d^*)\lvert g'(n^*)\rvert > 1$.

Let $N \ge 2$ be even and consider cells $i \in \mathbb{Z}/N\mathbb{Z}$ with Notch activity $n_i$ and Delta activity $d_i$ obeying $\dot n_i = f(\bar d_i) - n_i$, $\dot d_i = v\,(g(n_i) - d_i)$, where $\bar d_i = \tfrac12(d_{i-1} + d_{i+1})$, $v > 0$, $f \in C^1$ is increasing and $g \in C^1$ is decreasing on $[0, \infty)$. Let $(n^*, d^*)$ be the homogeneous steady state, $n^* = f(d^*)$, $d^* = g(n^*)$, and let $q_k = \cos(2\pi k/N)$, $k = 0, \dots, N-1$, be the eigenvalues of the averaging operator.

**Theorem (Collier–Monk–Maini–Lewis 1996).** Under the hypotheses above the linearization restricted to mode $k$ is $\begin{pmatrix} -1 & q_kf'(d^*) \\ vg'(n^*) & -v \end{pmatrix}$, with trace $-1 - v < 0$ and determinant $v\left( 1 + q_kf'(d^*)\lvert g'(n^*)\rvert \right)$, so mode $k$ is unstable if and only if

$$
1 + \cos\!\left( \frac{2\pi k}{N} \right) f'(d^*)\,\lvert g'(n^*) \rvert < 0 .
$$

Since the smallest multiplier is $q_{N/2} = -1$, the homogeneous state is unstable if and only if $f'(d^*)\lvert g'(n^*)\rvert > 1$, and then the alternating mode $(-1)^i$ is the most unstable, although other modes with $q_k < -1/(f'(d^*)\lvert g'(n^*)\rvert)$ are unstable too (for $N = 8$ and $f'\lvert g'\rvert = 2$, the mode with $q = -\sqrt2/2$). For hexagonal cells, each averaging over its six neighbours on a periodic triangular arrangement whose side lengths are multiples of three, the smallest multiplier is $-1/2$ and the threshold becomes $f'(d^*)\lvert g'(n^*)\rvert > 2$.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Delta–Notch lattice model, its homogeneous steady state and the averaging operator
2. Discrete Fourier decomposition and the two-by-two linearization of each mode
3. Trace–determinant criterion for each mode, the instability threshold and the hexagonal case

## Sources

- [J. R. Collier, N. A. M. Monk, P. K. Maini and J. H. Lewis, *Pattern Formation by Lateral Inhibition with Feedback: a Mathematical Model of Delta-Notch Intercellular Signalling*, J. Theoret. Biol. 183 (1996), 429-446](https://doi.org/10.1006/jtbi.1996.0233)
