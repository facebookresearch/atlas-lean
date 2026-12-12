# Sharp deviation of exterior-disk harmonic measure from uniform measure

Fix $r>a>0$ and $z=re^{i\theta}$. On the boundary circle $|w|=a$ let $m$ be uniform probability measure. Let $\omega_z$ represent evaluation at $z$ of the bounded exterior harmonic extension of continuous real boundary data. With $q=a/r$ one has

$$
\sup_{E\ {\rm Borel}}|\omega_z(E)-m(E)|=\frac{2}{\pi}\arcsin q.
$$

The open arc about $ae^{i\theta}$ of angular half-width $\arccos q$ attains the positive difference. In the dual norm on continuous real data the answer is twice as large:

$$
\sup_{\substack{g\ \mathrm{continuous}\\\|g\|_\infty\le1}}\left|\int g\,d\omega_z-\int g\,dm\right|=\frac{4}{\pi}\arcsin q.
$$

The second supremum is not attained at any finite $r>a$. Thus the worst error over the unit ball of continuous boundary data is asymptotic to $4a/(\pi r)$ as $r\to\infty$, independently of $\theta$.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md): the normalized boundary integral uses $dm=d\phi/(2\pi)$, where $w=ae^{i\phi}$. Here harmonic measure for the unbounded exterior means the representing probability measure for **bounded** harmonic solutions.

## Proof depends on

- [Harmonic functions composed with holomorphic maps are harmonic](../comp-analytic-at.md): inversion $z\mapsto a^2/z$ transports the interior Poisson extension of the reflected datum $\phi\mapsto g(-\phi)$ to the bounded exterior solution. For uniqueness the difference of two such solutions is bounded by some $M$ and vanishes on the inner circle. Compare both signs on $a<|z|<R$ with the harmonic function $M\log(|z|/a)/\log(R/a)$ by the maximum principle and let $R\to\infty$.
- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): evaluating the disk kernel at the reciprocal point and reflecting the boundary angle gives $d\omega_z=P_q(\phi-\theta)\,dm$, with $P_q(t)=(1-q^2)/(1-2q\cos t+q^2)$. Its excess over $1$ is positive exactly where $\cos t>q$. Write $\beta=\arccos q$. On the arc $I$ given by $|t|<\beta$ modulo $2\pi$, substitution $v=\tan(t/2)$ gives $\omega_z(I)=(2/\pi)\arctan(((1+q)/(1-q))\tan(\beta/2))$. The argument is $\cot(\beta/2)$, so $\omega_z(I)=1-\beta/\pi$ whereas $m(I)=\beta/\pi$.
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): the excess density has mean zero. Its positive part has mass $1-2\beta/\pi=(2/\pi)\arcsin q$, and its negative part has the same mass. No Borel set gives a larger absolute difference. The integral of the absolute excess is twice this value; it bounds the error for $|g|\le1$. Continuous data approaching its sign, for example $g_j=\max(-1,\min(1,j(P_q-1)))$ in the rotated angle, approach the bound by dominated convergence. Equality would require $g$ or $-g$ to take the values $1$ on the entire positive arc and $-1$ on the negative arc, by continuity and strict sign there. These requirements are incompatible at their common endpoints. Finally $\arcsin q/q\to1$ gives the stated far-field equivalent.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=239), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, Exercise 6.4.2(a)–(b), (6.4.16)–(6.4.20), printed pp. 229–230. The exterior Poisson kernel and limiting boundary mean are posed as an exercise in this passage. The exact deviations, extremizing arc and nonattainment for continuous data are deductions obtained by integrating the positive and negative parts of the kernel difference.
