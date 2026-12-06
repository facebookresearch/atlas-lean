# Continuous realization of a Markov family via a moment bound

Let $E=[l,r]$ be a compact real interval with its Borel $\sigma$-algebra. Let $(K_t)_{t\ge 0}$ be Markov kernels on $E$ with $K_0(x,\cdot)=\delta_x$ and $K_{s+t}=K_sK_t$. Suppose that for some $p>0$, $a>0$ and $0\le C<\infty$,

$$
\int_E |y-z|^p\,K_h(z,dy)\le C h^{1+a}
\qquad(z\in E,\ 0\le h\le 1).
$$

For each $x\in E$, the coordinate process $X_t(\omega)=\omega(t)$ under the [canonical path measure](path-measure.md) $P_x$ has an $E$-valued modification with every path continuous and starting at $x$. The modification has transition kernels $K_t$ at deterministic times for its own natural filtration. Here *modification* means equality $P_x$-almost surely at each fixed time, not indistinguishability from $X$.

## Proof

Fix $x$. The Chapman–Kolmogorov equations make the successive kernel products consistent when intermediate times are deleted. Kolmogorov extension gives $P_x$ on $E^{[0,\infty)}$ with the product $\sigma$-algebra and precisely these ordered finite-dimensional laws. This supplies the laws of the coordinates, not continuity of the raw paths.

**From one step to an increment.** Set $q=1+a$. For $s<t$, write $h=t-s$. The two-coordinate law is $K_s(x,dz)K_h(z,dy)$, so for $h\le 1$ the uniform one-step estimate gives

$$
\mathbb E_x|X_t-X_s|^p
=\int_E K_s(x,dz)\int_E |y-z|^p\,K_h(z,dy)
\le \int_E C h^q\,K_s(x,dz)=C h^q.
$$

For $h>1$, every increment is at most $D=r-l$ in absolute value, so its $p$-th moment is at most $D^p\le D^p h^q$. The diagonal increment is zero; interchanging $s,t$ covers the other order. Thus the bound on the whole half-line is $M|t-s|^q$, with $M=\max\{C,D^p\}$. This includes $D=0$. Each pair of real coordinates is measurable, since both evaluations and the inclusion $E\hookrightarrow\mathbb R$ are measurable.

**A continuous version on the same space.** Apply the real-valued Kolmogorov continuous-modification theorem with $p>0$ and $q>1$. It gives one process $Y$ on $[0,\infty)$ with measurable coordinates and all paths continuous, such that $P_x(Y_t=X_t)=1$ for each $t$. Moreover $Y_0(\omega)=X_0(\omega)$ for every $\omega$. If a raw path stays in a closed subset of $\mathbb R$, its $Y$-path stays there too. Taking that closed set to be $E$ shows that *every* $Y$-path is $E$-valued.

The zero-time marginal is $K_0(x,\cdot)=\delta_x$. Thus $N=\{X_0\ne x\}$ is a measurable null set, though it need not be empty on the full product space. Set $Z_t=Y_t$ off $N$ and $Z_t=x$ on $N$ for all $t$. This replaces a whole path by a constant path on the same measurable event for every $t$. Each $Z_t$ is measurable, every path is continuous in $E$ and starts at $x$, and $P_x(Z_t=X_t)=1$ for each fixed $t$.

**The natural Markov property.** For any finite list of times, intersect the finitely many events of agreement: $Z$ has the same joint law there as $X$. Fix $s<t$, a bounded Borel $f:E\to\mathbb R$, and a cylinder $A$ determined by finitely many $Z_u$ with $u\le s$. Include $s$ among those times, sort the distinct times, and append $t$. Integrating $f$ against the last kernel of this joint law gives

$$
\mathbb E_x[\mathbf 1_A f(Z_t)]
=\mathbb E_x[\mathbf 1_A (K_{t-s}f)(Z_s)],
\qquad (K_h f)(z)=\int_E f(y)\,K_h(z,dy).
$$

The cylinders form a $\pi$-system containing the whole space and generate $\mathcal F_s^Z=\sigma(Z_u:0\le u\le s)$. For fixed $f,s,t$, the events satisfying the identity form a Dynkin system by bounded convergence, so the identity holds for every $A\in\mathcal F_s^Z$. Since $(K_{t-s}f)(Z_s)$ is $\mathcal F_s^Z$-measurable, it is a version of $\mathbb E_x[f(Z_t)\mid\mathcal F_s^Z]$. The case $t=s$ follows from $K_0(z,\cdot)=\delta_z$. No common event of agreement over all times, enlarged filtration, or stopping-time assertion is needed.

## Two probes

- **Reflected Brownian motion.** On $[0,1]$ put $\varphi(z)=\operatorname{dist}(z,2\mathbb Z)$ and let $K_h(x,\cdot)$ be the law of $\varphi(x+B_h)$ for standard Brownian motion $B$. Folding gives a semigroup: $z=2k\pm\varphi(z)$ for some integer $k$, so periodicity, evenness and the symmetry of an independent Brownian increment give the same folded transition from $z$ as from $\varphi(z)$. The fold fixes $[0,1]$ and is $1$-Lipschitz. Hence $|\varphi(x+B_h)-x|^4\le |B_h|^4$, whose mean is $3h^2$. Thus $p=4$, $q=2$ work uniformly, including at both reflecting endpoints.
- **A two-state jump chain.** Let $u\ne v$ have rates $\lambda$ from $u$ to $v$ and $\mu$ back. Starting from $u$, the probability $b(h)$ of being at $v$ solves $b'(h)=\lambda(1-b(h))-\mu b(h)$ with $b(0)=0$. If $\lambda>0$, then $b(h)=\lambda(1-e^{-(\lambda+\mu)h})/(\lambda+\mu)=\lambda h+O(h^2)$. The moment is $|v-u|^p b(h)$, so dividing by $h^{1+a}$ gives an unbounded ratio as $h\downarrow0$ for every $a>0$. The same test applies from $v$ with the rates interchanged. An absorbing state has zero increment there; failure of the uniform estimate needs only one state with positive exit rate. If both rates vanish, the constant realization has zero increments. To view the probe as kernels on a whole interval containing $u,v$, leave every other starting point fixed.

## Depends on

- [Path-space measure of a Markov semigroup](path-measure.md)

## Proof depends on

- [Kolmogorov extension theorem](../../foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Ordered finite projections of the Markov path measure](map-ordered-path-measure.md)
- [Kolmogorov continuous-modification theorem for real-valued processes](../../stochastic-calculus/kolmogorov-continuity-theorem/exists-continuous-modification.md)

## Expansion

For a general compact metric state space the diameter still bounds long increments. The continuity step, however, needs a modification theorem for processes valued in that space; the real-valued theorem used here applies because the interval is a closed subset of the real line.

## Sources

- `MathlibExt/Probability/MarkovSemigroupProjective.lean`, `map_ordered_pathMeasure`: the finite-coordinate laws of the canonical measure.
- `MathlibExt/Probability/KolmogorovContinuousModification.lean`, `exists_continuous_modification`: the real-valued modification on the nonnegative half-line, including its time-zero and closed-set clauses.
- R. Degenne, D. Ledvinka, E. Marion and P. Pfaffelhuber, *Formalization of Brownian motion in Lean* (2025), <https://arxiv.org/abs/2511.20118>, Section 2.3 and Theorem 4.20 (Kolmogorov–Chentsov theorem).
