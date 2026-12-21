# Transporting Lyapunov flags and changing the clock

A measured factor changes where a matrix is read; a change of basis changes its coordinates. Neither changes the number of time steps. Taking a product between visits to a section does change that number. In each case start with a probability-preserving base and a real invertible matrix cocycle whose one-step positive log norms, forward and inverse, are integrable.

## Expansion

- Let $h:(X,\mu,T)\to(Y,\nu,S)$ be measurable with $h_*\mu=\nu$ and $hT=Sh$ a.e. A matrix family $N$ on $Y$ pulls back to $N\circ h$; its $n$-step product is $N_n\circ h$ a.e. The moment bounds and the common full-measure set for vectors pull back too, giving precisely $\lambda_i\circ h$ and $V_i\circ h$, with their original multiplicities.
- For measurable $C:X\to GL_d(\mathbb R)$ with $\log^+\|C^{\pm1}\|\in L^1$, the coordinate change $M'(x)=C(Tx)M(x)C(x)^{-1}$ preserves the two moment conditions. Such changes form an equivalence relation (identity, inverse and composition); products telescope to $C(T^nx)P_n(x)C(x)^{-1}$.
- The endpoint logs $\log^+\|C(T^nx)^{\pm1}\|$ are $o(n)$ a.e., since the probabilities of exceeding $n\varepsilon$ are summable for every $\varepsilon>0$. Applying both norm bounds to the endpoint shows that the rates are unchanged and that the new flag at $x$ is $C(x)V_i(x)$.
- On a measurable $A$ of positive mass, use $\mu_A=\mu|_A/\mu(A)$ and the first positive return $r$ with $I(x)=T^{r(x)}x$. Work up to null sets: recurrence gives finite successive returns and $I$ preserves $\mu_A$. Each log moment of $Q(x)=P_{r(x)}(x)$ is bounded by the corresponding excursion sum of $h=\log^+\|M^{\pm1}\|$. For $h\ge0$, $\int_A\sum_{j<r}h(T^jx)\,d\mu\le\int_X h\,d\mu$ (sum from $j=0$). Indeed, truncate at $j\le N$ and use stationarity to write the terms as integrals of $h(T^Nx)$ on the disjoint events that the last visit through time $N$ was at $N-j$. This also gives $r\in L^1(\mu_A)$ by taking $h=1$.
- Write $r_k=\sum_{j=0}^{k-1}r\circ I^j$. Then $Q_k=P_{r_k}$ and $r_k/k\to b=\mathbb E_{\mu_A}[r\mid\mathcal I_I]$ a.e., with $1\le b<\infty$. Taking this subsequence in each vector limit multiplies all rates at a point by $b$ and leaves its flag and multiplicities unchanged. If $T$ is ergodic, so is $I$ and Kac's formula gives $b=1/\mu(A)$.
- On the uniform three-cycle with a singleton section and scalar matrix $2$, one return takes three steps: the induced exponent is $\log 8$. The positive entrance times on the whole cycle have mean $2$, not $3$; their ambient time average cannot replace the return-map average.

## Depends on

- [The forward growth filtration](lyapunov-flags.md)
- [Recurrence within a set of finite invariant measure](../ae-frequently-mem-of-mem.md)

## Proof depends on

- [Sublinear endpoint growth](../ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md)
- [Pointwise conditional-expectation limit](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, §1.2, Theorem 1.2, pp. 33–34; Lemma 2.10, pp. 51–52; Exercises E.9–10 and solutions, pp. 65, 71; E.17(1–4) and solution, pp. 67–68, 74–76. The clock in part (4) is the sum of successive return lengths along $I$, as in part (3).
