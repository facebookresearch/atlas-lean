# Moment propagation across two coordinate blocks

Split a binary sweep into its first $a$ coordinates and its last $b$ coordinates. Write $s=2^a$, $m=2^b$, $N=sm$, and $r=2^j$, with $a,b,j\ge0$ integers. Fix integers $q\ge1$ and $R\ge2\max(s,m)+2q+1$, and real coefficients $0\le\eta\le1$ and $0\le\kappa\le\tau$. For a signed occurrence of $(\alpha,\beta,\gamma)$, write $S(\alpha,\beta)$ for the sum of $x\log((|\alpha|+|\beta|)/x)$ over the positive row lengths of $\alpha$ and $\beta$ with multiplicity. Write $M_r(\lambda)$ for the dimension times the real part of the unnormalized trace of $(Q^*Q)^r$ on the Hilbert Specht space, where $Q$ is the chronological sweep at the depth in question.

For $t\ge1$, put $B_\tau(t,h)=\max\{0,\tau h\log t-h\log(t/h)\}$, taking $h\log(t/h)=0$ at $h=0$. Suppose that at **each** child size $t=s,m$, for **every** signed occurrence with remainder of size $h=|\gamma|$ in a shape $\mu\vdash t$, one has

$$
M_r(\mu)\le \exp\bigl(\eta S(\alpha,\beta)+B_\tau(t,h)\bigr).
$$

At the parent size $N$, take any signed occurrence in $\lambda\vdash N$ whose $\alpha$ and $\beta$ each have at most $q$ rows, and put $l=|\gamma|$. At the **same** order $r$,

$$
\begin{aligned}
M_r(\lambda)\le\exp\bigl(&\eta S(\alpha,\beta)+\tau l\log N-l\log(N/l)+6l\\
 &+mL(s)+sL(m)+H_\kappa(s,m)+(s+m)\log(l+1)\bigr),
\end{aligned}
$$

where the line error and the error from clipping the child budgets are

$$
\begin{aligned}
L(t)&=(6\lfloor\sqrt t\rfloor+28q^2+8q+2)\log R+8q+1,\\
H_\kappa(s,m)&=ms^{1-\kappa}\log s+sm^{1-\kappa}\log m.
\end{aligned}
$$

## Proof sketch

At dyadic order the full trace is bounded by a product trace for the column and row sub-sweeps. Compare it to a trace on signed words with $l$ distinctly marked positions. For each placement, the type projections control the passage between column and row bounds. Summing the placements and applying the occurrence dimension bound leaves one saving of $l\log(N/l)$ in the exponent. The error terms are still present at this step; the uniform theorem absorbs them.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](../binary-sweep-step-law.md)
- [Signed occurrences in Hilbert Specht sweeps](../signed-occurrence-model.md)
- [Weighted moment](../../weighted-moment.md)

## Proof depends on

- [Overlap of signed word-type projections](signed-word-projection-overlap.md)

## Sources

- [`signed_sweep_recurrence`, statement and marked-trace proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/SweepRecurrence.lean#L28-L115).
- [Clipped child budget](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/BudgetBounds.lean#L10-L18); [local trace error](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/LocalTraceBudget.lean#L37-L39) and [typed line error](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/OccupiedTrace.lean#L38-L39); [clipping error and sum over placements](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SignedSweeps/HoleCount.lean#L14-L32).
