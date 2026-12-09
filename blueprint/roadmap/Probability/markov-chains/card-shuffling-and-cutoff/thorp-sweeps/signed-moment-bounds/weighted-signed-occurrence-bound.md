# Weighted moment bound for every signed occurrence

For $d\ge1$, let $N=2^d$ and $\lambda\vdash N$. On the regular Hilbert Specht space $V_\lambda$, write $Q=\Pi_d\cdots\Pi_1$, where $\Pi_i$ averages uniformly over permutations within the two-point fibers of coordinate $i$ of the binary cube. The first coordinate acts first. Use the unnormalized trace and set

$$
M_r(\lambda)=\dim(V_\lambda)\,\operatorname{Re}\operatorname{tr}\bigl((Q^*Q)^r\bigr),\qquad \log 0=-\infty.
$$

Let $u,v,l$ be nonnegative integers with $u+v+l=N$, and let $\alpha\vdash u$, $\beta\vdash v$, $\gamma\vdash l$. A signed occurrence is an injective equivariant complex linear map

$$
(V_\alpha\otimes V_{\beta^\top})\otimes V_\gamma\longrightarrow V_\lambda
$$

for the action of $S_u\times S_v\times S_l$ on consecutive blocks. Set $S(\alpha,\beta)=\sum_x x\log((u+v)/x)$, summing the positive row lengths of $\alpha$ and $\beta$ with multiplicity. The entropy uses $\beta$, not $\beta^\top$; the empty sum is zero. All logarithms are natural.

There is $\eta_0>0$ such that for each $0<\eta<\eta_0$ there is $0<\kappa_0<\eta/256$ with the following property. For each $0<\kappa<\kappa_0$ there is **one integer** $r\ge1$ such that, for every $d\ge1$ and every signed occurrence as above,

$$
\log M_r(\lambda)\le c_d(\eta)S(\alpha,\beta)+
\begin{cases}
0,&l=0,\\
\max\{0,\ c_d(\kappa)l\log N-l\log(N/l)\},&l>0,
\end{cases}
\qquad c_d(x)=x\left(1-\frac{1}{2\sqrt d}\right).
$$

## Proof sketch

Choose a dyadic order large enough for the bounded depths and sparse cases. Keep that order fixed in a strong induction on $d$. The two smaller depths are $\lfloor d/2\rfloor$ and $\lceil d/2\rceil$. After truncating the signed partitions to bounded height, the two-block recurrence applies in the remaining range. The gain in the coefficients from the child depths to the parent absorbs the recurrence errors, leaving the displayed entropy and remainder budgets.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](../binary-sweep-step-law.md)
- [Signed occurrences in Hilbert Specht sweeps](../signed-occurrence-model.md)
- [Extended logarithm of the weighted moment](../../log-weighted-moment.md)

## Proof depends on

- [Moment propagation across two coordinate blocks](two-block-moment-recurrence.md)

## Sources

- [Comparator statement, sweep conventions and budgets](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SignedSweepMoment.lean#L119-L183); [documented scope and comparator link](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#L40-L61).
- [`OAI.SignedSweeps.signed_occurrence_moment_bound_fixed` and `signed_occurrence_moment_bound`, proofs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/UniformMoment.lean#L40-L146).
- OpenAI, [*Signed tensor densities and diagram budgets for the Thorp shuffle*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Signed-tensor-densities-and-diagram-budgets-for-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, Theorem 1.1 and its proof in §4.
