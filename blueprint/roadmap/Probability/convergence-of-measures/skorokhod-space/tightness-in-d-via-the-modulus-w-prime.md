# Tightness in $D([0,T],E)$ from compact containment and the modulus $w'$

Let $(E,r)$ be a complete separable metric space, $T>0$, and for $x\in D([0,T],E)$ and $\delta>0$ let

$$w'(x,\delta)=\inf\ \max_{1\le i\le m}\ \sup_{s,t\in[t_{i-1},t_i)}r\bigl(x(s),x(t)\bigr),$$

the infimum over all partitions $0=t_0<t_1<\cdots<t_m=T$ with $t_i-t_{i-1}>\delta$ for every $i$. For each $n$ let $X^n$ be a random element of the [Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D([0,T],E)$. Suppose

1. compact containment: for every $\varepsilon>0$ there is a compact $K\subseteq E$ with $\mathbb P\bigl(X^n_t\in K\text{ for all }t\le T\bigr)\ge1-\varepsilon$ for every $n$;
2. for every $\eta>0$, $\displaystyle\lim_{\delta\to0}\limsup_{n\to\infty}\mathbb P\bigl(w'(X^n,\delta)\ge\eta\bigr)=0$.

Then the laws of $X^n$ are tight in $D([0,T],E)$ with the J1 topology.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Expansion

**Measurability.** Fix $0<\delta<T$. If $a>w'(x,\delta)$, choose a partition with maximum
oscillation $b<a$. A J1 time change $\lambda$ aligning $x(t)$ with $y(\lambda(t))$ transports each
half-open interval to $[\lambda(t_{i-1}),\lambda(t_i))$. Each gap decreases by at most
$2\sup_t|\lambda(t)-t|$, so the positive slack in the strict gap inequalities keeps the transported
partition admissible when the displacement is small enough. If the spatial alignment error is
$e$, each transported interval has oscillation at most $b+2e$. For $y$ sufficiently close to $x$
this gives $w'(y,\delta)<a$, proving upper semicontinuity and hence Borel measurability. For
compact $K$, the event that all path values belong to $K$ is Borel: test the Borel evaluations
at rational times in $[0,T)$ and at $T$. Right-continuity and closedness recover every other
time before $T$.

**From a single path to uniform probability bounds.** A càdlàg path can be approximated
uniformly by a finite step path on half-open intervals, with the value at $T$ specified
separately. Once the approximation has been chosen, its partition has a positive minimum gap.
For smaller $\delta$ the partition is admissible, and its maximum oscillation for the original
path is at most twice the approximation error. Thus $w'(x,\delta)\to0$ as $\delta\downarrow0$.
For any $\eta>0$ and desired probability bound, condition 2 first gives a $\delta$ that works
for the tail in $n$. Shrink it further for the finitely many remaining $n$: the pointwise limit
and bounded convergence give the probability bound for each of them. Shrinking $\delta$ cannot
increase $w'$, so the tail bound is preserved.

**Deterministic compact closure.** Consider paths all valued in one compact $K$ whose
$w'(x,\delta)$ tend to zero uniformly as $\delta\downarrow0$. At a chosen accuracy $a>0$,
fix $\delta$ so that every path admits a partition of oscillation below $a$. Approximate it by the
step path using its left-end values in $K$ on the half-open intervals, and use its own value at
$T$. This gives uniform error below $a$. There are at most $T/\delta$ intervals. For each fixed
interval count, allow gaps at least $\delta$ and arbitrary values in $K$, including the terminal
value. These partition coordinates and values form a compact parameter space.

Use the [complete equivalent log-slope metric](d-0-t-e-is-polish-for-polish-e.md) $d^\circ$.
As the step-path parameters converge, map each limiting partition point to the corresponding
approximating one by an increasing piecewise-linear time change fixing $0$ and $T$. Its slopes
tend to one because the gaps are bounded below, and every secant slope lies between the smallest
and largest slope. The log-slope error therefore tends to zero, and the spatial error does too,
including at $T$. The approximating families form a finite union of compact sets in $d^\circ$.
Uniform approximation also bounds $d^\circ$ by the identity time change. Taking arbitrarily small
$a$ proves total boundedness in $d^\circ$; completeness gives compact closure in the J1 topology.

**A compact set of large probability.** Given $\varepsilon>0$, choose one compact $K$ by
compact containment with failure probability at most $\varepsilon/2$. For a sequence
$\eta_k\downarrow0$, choose $\delta_k>0$ so the uniform probabilities of
$w'(X^n,\delta_k)\ge\eta_k$ have sum at most $\varepsilon/2$. Intersect the containment event
with the countably many events $w'(x,\delta_k)<\eta_k$. The union bound gives probability at
least $1-\varepsilon$ for every law; monotonicity in $\delta$ gives uniform decay of $w'$ on
the intersection. Its closure is compact by the preceding argument.

The half-open modulus does not control $x(T)$. For example, real paths with $x_n(t)=0$ for
$t<T$ and $x_n(T)=n$ have $w'(x_n,\delta)=0$ for $0<\delta<T$, but the terminal marginals of
their Dirac laws are not tight. The compact containment condition includes $T$.

## Sources

- Raluca M. Balan and Becem Saidani, [*Weak convergence and tightness of probability measures in an abstract Skorohod space*](https://imar.ro/journals/Revue_Mathematique/pdfs/2020/2/4.pdf), *Rev. Roumaine Math. Pures Appl.* 65 (2020), 179–202, pp. 181–182, equations (1), (4), and (6): the complete metric, its uniform bound, and the strict-gap, half-open modulus for real paths on $[0,1]$.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 3, Section 13 (background).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 3, Sections 6 and 7 (background).
