# Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of càdlàg paths $x:[0,T]\to E$ (right-continuous on $[0,T)$, with left limits on $(0,T]$) and $\Lambda_T$ the set of increasing homeomorphisms $\lambda$ of $[0,T]$. The J1 metric is

$$d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr).$$

Then:

- the inclusion $C([0,T],E)\to D([0,T],E)$, with the uniform metric on $C([0,T],E)$, is $1$-Lipschitz and a topological embedding;
- for each $t\in[0,T]$ the evaluation $\pi_t(x)=x(t)$ is Borel measurable, and $\pi_t$ is continuous at every $x$ that is continuous at $t$ (in particular $\pi_0$ and $\pi_T$ are continuous).

For $E=\mathbb R$ with $r(a,b)=|a-b|$ this is the [Skorokhod space of real paths](skorokhod-space-d-0-t-with-j1-metric.md).

## Depends on

- [Skorokhod space D[0,T] with J1 metric](skorokhod-space-d-0-t-with-j1-metric.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)

## Expansion

**Metric.** The supremum terms are finite because a càdlàg path on a compact interval is
bounded by right-continuity and the existence of left limits. The identity time change gives
$d(x,x)=0$. Inverting a time change preserves its displacement from the identity and, by
reindexing the supremum, exchanges the two paths in the spatial error. For the triangle
inequality, if $\lambda$ aligns $x$ with $y$ and $\mu$ aligns $y$ with $z$, use $\mu\circ\lambda$
for $x$ and $z$. Its displacement and spatial error are each bounded by the sum of the
corresponding errors, so taking infima gives the inequality.

If $d(x,y)=0$, choose $\lambda_n$ for which both errors tend to zero. Then $x(s)=y(s)$ at each
continuity time $s$ of $y$, since $\lambda_n(s)\to s$. These times are dense: for each $\eta>0$,
infinitely many jumps of size at least $\eta$ would have distinct times accumulating from one
side at some $a\in[0,T]$. Near $a$ on that side, both the values and the left limits at those
jump times lie arbitrarily close to the corresponding one-sided limit (to $y(a)$ on the right),
which contradicts the jump size. Thus the jumps are at most countable. Right-continuity gives
equality at every $t<T$ by taking continuity times decreasing to $t$. At $T$, each $\lambda_n$
fixes $T$, so the spatial error directly gives equality there.

**Continuous limits and evaluation.** The identity time change bounds $d$ by the uniform
distance. For $x_n\to x$ in J1, choose $\lambda_n$ so both errors tend to zero in the orientation
of $d(x_n,x)$: the spatial error compares $x_n(s)$ with $x(\lambda_n(s))$. If $x$ is continuous,
uniform continuity on $[0,T]$ makes $\sup_s r(x(\lambda_n(s)),x(s))$ tend to zero. The triangle
inequality then gives uniform convergence, hence the embedding. At an interior continuity time
$t$ of $x$, use $\lambda_n(t)\to t$ and continuity at $t$ to get $x(\lambda_n(t))\to x(t)$;
the spatial error gives $x_n(t)\to x(t)$. At either endpoint the time change fixes the evaluation
time, so the spatial error alone bounds the evaluation error, even if $x$ jumps at $T$.

**Borel evaluation.** For a nonempty closed set $F\subseteq E$, put
$f(u)=\min(1,\operatorname{dist}(u,F))$, a bounded $1$-Lipschitz function. For each $t<T$ and
$0<\varepsilon<T-t$, the scalar average

$$x\longmapsto \frac{1}{\varepsilon}\int_t^{t+\varepsilon} f(x(s))\,ds$$

is J1-continuous. Indeed, along a J1-convergent sequence the integrands converge at every
continuity time of the limit path, hence almost everywhere. The scalar integrands are càdlàg and
measurable, and bounded by $1$, so dominated convergence applies. Right-continuity makes the
averages tend to $f(x(t))$ along any fixed sequence $\varepsilon_k\downarrow0$ within this range.
The pointwise limit is Borel, and its zero set is $\pi_t^{-1}(F)$. The empty closed set is trivial.
At $T$ use continuity of $\pi_T$ directly.

## Sources

- Adam Jakubowski, [*The Skorokhod space in functional convergence: a short introduction*](https://public.econ.duke.edu/~get/browse/courses/883/Spr15/COURSE-MATERIALS/Z_Papers/kievtopologies.pdf), p. 1, equation (1): time-change convergence for real paths on $[0,1]$ and its equivalence to uniform convergence at continuous limits in that setting. The page also mentions the Polish-space extension.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Chapter 3 (background on the Skorokhod topology).
