# First-order averaging of oscillator amplitude and phase

Let $f:D\to\mathbb R$ be $C^1$ on an open set $D\subseteq\mathbb R^2$. For radius $r>0$ and angle $s\in\mathbb R$ put $F(r,s)=f(r\sin s,r\cos s)$ whenever the argument lies in $D$. Fix $L,\varepsilon_0>0$ and a bounded connected open set $U$ of pairs $(r,\phi)$ whose closure lies in $(0,\infty)\times\mathbb R$. Require that for each pair in this closure the whole circle of radius $r$ about zero lies in $D$.

For each $0<\varepsilon\le\varepsilon_0$ consider a real $C^2$ solution on $0\le t\le L/\varepsilon$ of

$$
\ddot x+x=\varepsilon f(x,\dot x),\qquad
x=r\sin(t-\phi),\qquad \dot x=r\cos(t-\phi),
$$

where $r,\phi$ are $C^1$ functions of $t$ with values as a pair in $U$. Use a real phase, not its reduction modulo $2\pi$, with the same initial pair $(r_0,\phi_0)$ for every $\varepsilon$. The exact polar equations, with $s=t-\phi(t)$, are

$$
\dot r=\varepsilon\cos s\,F(r,s),\qquad
\dot\phi=\frac{\varepsilon}{r}\sin s\,F(r,s).
$$

In slow time $\tau=\varepsilon t$, let $(R,\Phi)$ be a $C^1$ solution in $U$ throughout $[0,L]$ with $(R(0),\Phi(0))=(r_0,\phi_0)$ of the averaged equations

$$
\begin{aligned}
\frac{dR}{d\tau}&=\frac{1}{2\pi}\int_0^{2\pi}\cos s\,F(R,s)\,ds,\\
\frac{d\Phi}{d\tau}&=\frac{1}{2\pi R}\int_0^{2\pi}\sin s\,F(R,s)\,ds.
\end{aligned}
$$

Then some $C>0$ independent of $t$ and $\varepsilon$ gives the Euclidean error bound

$$
\big\|(r(t),\phi(t))-(R(\varepsilon t),\Phi(\varepsilon t))\big\|_2
< C\varepsilon\qquad(0\le t\le L/\varepsilon,\quad 0<\varepsilon\le\varepsilon_0).
$$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the two averages over the fast angle.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): $U$ with its subspace topology.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Euclidean space](../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Chain rule in one variable](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Local Lipschitz control from $C^1$ regularity](../../ordinary-differential-equations/dependence-on-initial-data/locally-lipschitz-on-of-is-open.md): apply to the polar field away from zero radius.
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md): compactness of the closure of the polar region.
- [Integral Gronwall inequality](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Remarks

The source's claims beyond the statement above. Sanders, Verhulst and Murdock also explain the formal two-time calculation: to suppress secular growth in the first correction, they set the mean of its fast forcing to zero, recovering the slow dynamics of the leading term by averaging (§3.5, pp. 62–63, starting at (3.5.1)).

## Sources

- J. A. Sanders, F. Verhulst and J. Murdock, [*Averaging Methods in Nonlinear Dynamical Systems*](https://www.cs.vu.nl/~jansa/ftp/BK0/book.pdf#page=44), Springer, revised second edition, copy dated 15 June 2007, §2.2, (2.2.1)–(2.2.2) and the phase-independent integrals on pp. 22–23; §2.8, (2.8.1)–(2.8.4), Theorem 2.8.1 and Lemma 2.8.2, pp. 30–33. Here $f$ denotes their $g$; the common region for the comparison is in polar coordinates, separated from $r=0$.
