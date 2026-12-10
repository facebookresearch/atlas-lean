# Extension of consistent measures on the canonical filtration of continuous paths

Let $E$ be a Polish space, $\Omega=C([0,\infty),E)$ with coordinate maps $X_t(\omega)=\omega(t)$, $\mathcal F_t=\sigma(X_s:s\le t)$ and $\mathcal F=\sigma\bigl(\bigcup_{t\ge0}\mathcal F_t\bigr)$. Let $P_t$, $t\ge0$, be probability measures on $(\Omega,\mathcal F_t)$ that are consistent: $P_u$ restricted to $\mathcal F_t$ is $P_t$ whenever $t\le u$. Then there is a unique probability measure $P$ on $(\Omega,\mathcal F)$ whose restriction to $\mathcal F_t$ is $P_t$ for every $t\ge0$.

## Proof

**What a finite horizon observes.** Write $H_t=C([0,t],E)$ and $r_t\omega=\omega|_{[0,t]}$. Choose a bounded complete metric $d$ inducing the topology of $E$. The uniform metric $d_t$ on $H_t$ is complete: a uniformly Cauchy sequence has a pointwise limit in $E$, the convergence is uniform, and the limit is continuous.

To see separability for $t>0$, take a countable basis of metric balls in $E$ with centers in a countable dense set and positive rational radii. Divide $[0,t]$ into $2^k$ equal closed intervals $I_j$. For each choice of a basis ball $U_j$ per interval, the condition $f(I_j)\subset U_j$ for every $j$ defines an open set in $H_t$, since each $f(I_j)$ is compact. These sets, over all $k$ and choices of balls, form a countable basis: given $f$ and $\varepsilon>0$, uniform continuity gives a mesh on which each image has diameter less than $\varepsilon/4$. Enclose each image in a basis ball of diameter less than $\varepsilon$ by taking its center close to a point of the image. Any path satisfying these same conditions is within $\varepsilon$ of $f$ in $d_t$. Choosing a path from each nonempty basis element gives a countable dense set; no interpolation in $E$ is needed. At $t=0$, evaluation identifies $H_0$ with $E$. Thus every $H_t$ is Polish.

For a countable dense $D_t\subset[0,t]$ (take $D_0=\{0\}$), continuity gives

$$
\{g:d_t(g,f)\le a\}=\bigcap_{s\in D_t}\{g:d(g(s),f(s))\le a\}\qquad(a\ge0).
$$

Open balls are countable unions of smaller closed balls, and second countability makes every open set a countable union of open balls. Thus the evaluations on $D_t$ generate all Borel sets of $H_t$, and no others since evaluations are continuous. Pulling back by $r_t$ gives $\mathcal F_t=r_t^{-1}\mathcal B(H_t)$: evaluation at $s\le t$ after restriction is $X_s$. Restriction is onto: extend $f\in H_t$ by $f(t)$ after $t$. Consequently each event in $\mathcal F_t$ has a unique representation $r_t^{-1}B$ with $B\in\mathcal B(H_t)$. The law $\mu_t=(r_t)_*P_t$ on $H_t$ uses only $\mathcal F_t$. For $s\le t$ the continuous restriction $r_{t,s}:H_t\to H_s$ satisfies $(r_{t,s})_*\mu_t=\mu_s$ by consistency and $r_s=r_{t,s}\circ r_t$.

**A law on compatible segments.** Integer horizons are cofinal, so $\mathcal F=\sigma(\bigcup_{n\ge0}\mathcal F_n)$. Use $H_n$, not $E$, as the $n$th factor of a countable product. For a nonempty finite $J\subset\mathbb N$ and $m=\max J$, give $\prod_{j\in J}H_j$ the law of $(r_{m,j}f)_{j\in J}$ for $f$ of law $\mu_m$; on the empty product use its unit point mass. Any horizon $k\ge m$ gives the same law, by composition of restrictions and $(r_{k,m})_*\mu_k=\mu_m$. In particular dropping coordinates gives the law for the smaller index set. The Kolmogorov extension theorem applied to these projective Borel probabilities gives a measure $Q$ on $\prod_n H_n$ with the prescribed marginals. It has mass one by any one-coordinate marginal. The product $\sigma$-field is Borel for the product topology, since the factors are second countable and there are countably many.

For each $n$, the condition $r_{n+1,n}f_{n+1}=f_n$ is closed (restriction is continuous and the diagonal of $H_n$ is closed). It has probability one by the prescribed two-coordinate law. Their **countable** intersection $S$ is therefore closed and has $Q(S)=1$. Each tuple in $S$ gives exactly one path $G((f_n))(s)=f_n(s)$ for any integer $n\ge s$: the values agree, and around each finite time the path agrees with one continuous segment on a larger interval. With uniform convergence on compact intervals on $\Omega$, $G:S\to\Omega$ is a homeomorphism. Its inverse is $\omega\mapsto(r_n\omega)_n$, and uniform closeness of the $n$th segments controls the glued paths on every compact interval contained in $[0,n]$. In particular $G$ is measurable for $\mathcal F$: $r_n\circ G$ is the $n$th projection and these restrictions generate $\mathcal F$. Thus continuity of the resulting paths comes from gluing, not from a claim about sample paths of an arbitrary product law.

**Extension and uniqueness.** Push the probability induced by $Q$ on the subspace $S$ forward by $G$ to obtain $P$. For every Borel $B\subset H_n$,

$$
P(r_n^{-1}B)=Q\{(f_j): f_n\in B\}=\mu_n(B)=P_n(r_n^{-1}B).
$$

This proves agreement on $\mathcal F_n$, hence on $\mathcal F_t$ by choosing $n\ge t$ and using consistency. In particular the cylinder content $c(A)=P_n(A)$ for $A\in\mathcal F_n$ is a premeasure on the algebra $\mathcal A=\bigcup_n\mathcal F_n$: for disjoint $A_i\in\mathcal A$ whose union belongs to $\mathcal A$, countable additivity follows from $c=P|_{\mathcal A}$ even when their horizons are unbounded. Finite additivity by itself would not give this step. Two extensions agree on $\mathcal A$, a generating $\pi$-system because any two finite horizons fit in one. Their agreement sets form a Dynkin system (both measures are probabilities), so the $\pi$–$\lambda$ theorem gives equality on $\mathcal F$.

**Why consistency alone is not enough.** On $\mathbb N=\{0,1,\dots\}$ let $\mathcal G_n$ have atoms $\{0\},\ldots,\{n-1\}$ and $T_n=\{n,n+1,\ldots\}$. The law $\delta_n|_{\mathcal G_n}$ assigns mass one to $T_n$; every later law has the same restriction. An extension would give mass one to all $T_n$, contradicting continuity from above since $T_n\downarrow\varnothing$. Taking $\mathcal G_t=\mathcal G_{\lfloor t\rfloor}$ and the corresponding laws gives the same example in continuous time.

## Depends on

- [Natural filtration of a process](../stochastic-calculus/blumenthal-zero-one-law/natural-filtration.md)
- [Probability measure](probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Continuous maps are Borel measurable](../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Kolmogorov extension theorem](kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Borel σ-algebra of a countable product](../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Dynkin's π–λ theorem](../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

Locate the precise result in the cited edition and compare its state space, time interval, and filtration with the statement above. In particular, distinguish laws on the raw finite-horizon fields from laws already given on the full path Borel field. If the cited result is narrower, identify a published source that settles the remaining generality.

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Springer, 1979, Chapter 1.
