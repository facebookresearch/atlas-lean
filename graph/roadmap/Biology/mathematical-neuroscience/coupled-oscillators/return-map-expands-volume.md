# The return map expands volume

Let $N \ge 2$, let $f, g : [0, 1] \to [0, 1]$ satisfy the [state-function](state-function.md) hypotheses ($f$ smooth, $f(0) = 0$, $f(1) = 1$, $f' > 0$, $f'' < 0$, inverse $g$), and let the group pulse strengths satisfy $s(k) > 0$ for every group size $k \ge 1$. The groups of a phase configuration $\phi \in [0, 1)^N$ are the classes of oscillators that share a phase; under [firing](fire.md) a group of size $k$ fires with strength $s(k)$, so groups merged by an absorption act as single oscillators with their own strengths. Fix a partition of the $N$ oscillators into $K \ge 2$ classes and one class $c_0$ of it, and let $Z$ be the set of configurations whose groups are exactly these classes and whose oscillators in $c_0$ have phase $0$ (the group $c_0$ has just fired). The phases of the other $K - 1$ groups identify $Z$ with the set of points of $(0, 1)^{K-1}$ with pairwise distinct coordinates. Let $D \subseteq Z$ be the set of $\phi \in Z$ such that each of $\operatorname{fire}^{[1]}(\phi), \dots, \operatorname{fire}^{[K]}(\phi)$ still has $K$ groups, that is, no absorption occurs during the next $K$ firings. Then $D$ is open in $Z$, the return map $R = \operatorname{fire}^{[K]}$ is differentiable at every point of $D$ in these coordinates, and its Jacobian determinant satisfies $\lvert \det DR(\phi) \rvert > 1$ for every $\phi \in D$.

## Depends on

- [State Function](state-function.md)
- [Fire](fire.md)

## Proof depends on

- [The firing map expands](has-deriv-at-firing-map-lt-neg-one.md)

## Sources

- R. E. Mirollo and S. H. Strogatz, Synchronization of pulse-coupled biological oscillators, SIAM J. Appl. Math. 50 (1990), 1645–1662: the return map and its volume expansion in the proof of the theorem on non-absorbing states. <https://doi.org/10.1137/0150098>
