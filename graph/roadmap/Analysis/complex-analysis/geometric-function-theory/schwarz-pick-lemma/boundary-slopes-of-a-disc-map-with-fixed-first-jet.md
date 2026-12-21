# Boundary slopes of a disc map with fixed first jet

Let $\mathbb D=\{z:|z|<1\}$. Fix $c\in\mathbb C$, distinct points $\zeta_1,\ldots,\zeta_m$ on the unit circle ($m\ge1$), and positive finite numbers $d_1,\ldots,d_m$. Seek holomorphic $f:\mathbb D\to\mathbb D$ with $f(0)=0$, $f'(0)=c$ and **exact** boundary slopes

$$
 \angle\lim_{z\to\zeta_j}\frac{1-f(z)}{1-\overline{\zeta_j}z}=d_j\quad(1\le j\le m).
$$

The limit is taken on each region $|z-\zeta_j|\le A(1-|z|)$ for fixed $A>1$. In particular $f$ tends to $1$ there, and its derivative has nontangential limit $d_j\overline{\zeta_j}$. Additional boundary preimages of $1$ are allowed. Put

$$
 p_j=1/d_j,\qquad M=1-\sum_jp_j,\qquad h=c-\sum_jp_j\overline{\zeta_j}.
$$

There is a solution precisely in the following mutually exclusive cases:

- $M=0$ and $h=0$: the solution is unique.
- $M>0$ and $|h|<M$: there are infinitely many solutions.
- $M>0$ and $|h|=M$, with $\overline{h/M}$ different from every $\zeta_j$: the solution is unique.

In particular, the closed-disc inequality $|h|\le M$ alone is insufficient: when the residual mean is extremal, its forced atom must not increase a slope mass already prescribed.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): for a disc map fixing the origin, the Cayley transform $H=(1+f)/(1-f)$ has $H(0)=1$ and strictly positive real part. Conversely, $f=(H-1)/(H+1)$ maps into the open disc whenever $\operatorname{Re}H>0$; both assertions follow by taking squared moduli.
- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md): write $K_\eta(z)=(1+\bar\eta z)/(1-\bar\eta z)$ for $|\eta|=1$. We integrate this kernel against a probability measure, not necessarily a density relative to arclength. Its real part $(1-|z|^2)/|1-\bar\eta z|^2$ is positive; the kernel and its derivatives are uniformly bounded in $\eta$ on each compact subdisc.

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md): Teschl’s disc representation gives $H(z)=\int K_\eta(z)\,d\mu(\eta)$ for a circle probability. To see the normalization and the limiting measure directly, for $0<r<1$ take the densities $\operatorname{Re}H(r\eta)$ against normalized arclength. Their integrals are $1$ by the Taylor expansion at zero. Expanding $K_\eta(z)=1+2\sum_{k\ge1}\bar\eta^k z^k$ and integrating the convergent Fourier series of the density shows that its kernel integral equals $H(rz)$: the $k$th positive-order coefficient is the $k$th coefficient of $H$ multiplied by $r^k$. All series converge absolutely for fixed $r,|z|<1$. These measures are tight on the compact circle. Along a subnet as $r\uparrow1$ they converge weakly, and the continuous kernel at each $z$ gives the claimed representation. Conversely each circle probability gives such an $H$ by the positive real part and locally uniform kernel expansion.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the Taylor coefficients determine all $\int\bar\eta^k\,d\mu$ for $k\ge1$; conjugation gives the opposite powers since $\mu$ is real, and the constant moment is its total mass. Thus equal functions give equal integrals on all trigonometric polynomials. These form a unital self-conjugate algebra separating the points of the circle, hence uniformly dense in its continuous complex functions.
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md): agreement on continuous tests forces equality of the finite Borel measures. We therefore have a bijection between the circle probabilities and the disc maps under consideration before imposing the slope and first-derivative constraints. At zero, $H^\prime(0)=2f^\prime(0)=2\int\bar\eta\,d\mu(\eta)$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): fix a boundary point $\zeta$ and set $w=1-\bar\zeta z$. On the stated nontangential region, $|w|/|1-\bar\eta z|\le A$ for every $\eta$. As $z\to\zeta$, $wK_\eta(z)$ tends to $2$ at $\eta=\zeta$ and to zero elsewhere, with magnitude at most $2A$. Likewise $w^2K_\eta^\prime(z)=2\bar\eta w^2/(1-\bar\eta z)^2$ tends to $2\bar\zeta$ at the atom and zero elsewhere, bounded by $2A^2$. Dominated convergence gives $wH(z)\to2p$ and $w^2H^\prime(z)\to2\bar\zeta p$, where $p=\mu(\{\zeta\})$. If $p>0$, then $(1-f)/w=2/[w(H+1)]\to1/p$ and $f^\prime=2H^\prime/(H+1)^2\to\bar\zeta/p$. Conversely a finite positive prescribed slope $d$ gives $w(H+1)\to 2/d$, already along the radius, so $p=1/d$. This identifies the **exact** mass, not just a lower bound.

Subtract the masses $p_j$ at the marked points. The residual positive measure $\nu$ has mass $M$, has no atoms at those points, and satisfies $\int\bar\eta\,d\nu=h$. If $M<0$ or $|h|>M$ this is impossible. When $M=0$, the residual must vanish; conversely if $h=0$ the prescribed atoms give the unique probability and hence the unique map. For $M>0$ normalize $\nu$ by $M$ and put $q=h/M$. If $|q|=1$, the integral of $|\bar\eta-q|^2$ against that probability is $1-|q|^2=0$. It must be the point mass at $\bar q$. This supplies a unique solution when $\bar q$ is unmarked and none otherwise: a mass there cannot be added without changing an exact slope.

If $|q|<1$, take any straight line through $q$ in the plane of the variable $\bar\eta$, excluding the finitely many lines through one of the conjugate marked points. Its two endpoints on the unit circle are distinct, unmarked in this variable, and enclose $q$ strictly between them. There are positive weights of sum one giving $q$ as their convex combination (linear interpolation along the chord). Put these weights at the **conjugates** of the endpoints and multiply by $M$. This residual has the required mass and moment and adds no mass at a prescribed point. Different admissible lines give different two-point supports and hence different residual measures; the kernel representation then gives infinitely many distinct maps.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed pp. 120–121, for the positive-real disc representation and its normalization. The exact atom–slope equivalence, first-jet feasibility criterion, forbidden residual atoms and uniqueness classification are deductions here.
