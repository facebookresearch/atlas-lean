# Density bounds with conditional row information for the actual-row Gaussian experiment

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $m+r<d-1$ and $r\ge q$. Let $P$ be a joint probability of $(S,W,X)$, with $S$ on the unit sphere in $\mathbb R^d$, $W$ countable with measurable singletons, and $X$ an array of $m$ real rows. Assume the $(S,X)$ marginal is $\nu\otimes\gamma_m$ for the standard Gaussian row law $\gamma_m$ and a probability $\nu$ with $\nu\le\max(H,0)\sigma_d$ for some real $H$. Here $\sigma_d$ is the uniform sphere law. Assume the message entropy $H(W)$ is finite, in nats.

For each positive-mass message $w$, choose any finite measure $\rho_w\ll\sigma_d$ and constants $B_w,D_w>0$ for which every ambient closed ball of radius $t>0$ has $\rho_w$-mass at most both $B_wt^{m+r}$ and $D_wt^{d-1}$. Extend these families on zero-mass messages by $\rho_w=0$ and $B_w=D_w=1$. As in the [product-reference bound](actual-row-smoothed-and-exact-bounds.md), assume

$$g(w)=\log\bigl(1+e^{9d}B_w(1+\max(0,\log(D_w/B_w)))\bigr)$$

is integrable in the signal–message marginal. The measures $\rho_w$ are selected measures, not assumed to be posteriors. Append $r$ fresh Gaussian rows $Z$ independently of $(S,W,X)$, write $G=(X,Z)$ and $Y=GS$, and use the same smoothed and exact density values $A_\delta=D_\delta(\rho_W;G,Y)$ and $A_0=D_0(\rho_W;G,Y)$ as in the product-reference bound. Put $I=I_P(X;W\mid S)$, using the conditionally independent reference formed from the two marginal kernels given $S$.

- $I$ is finite and $I\le H(W)$. The conditional law of $Y$ given $(G,W)$ is almost everywhere absolutely continuous with respect to volume, and $A_{1/j}\to A_0$ almost surely as the positive integer $j$ tends to infinity.
- For each $\delta>0$, the log of one plus the real projection of $A_\delta$ is integrable, and so is the corresponding log for the exact density $A_0$. Each expectation is at most $I/q+\mathbb E g(W)\le H(W)/q+\mathbb E g(W)$.
- The positive log part of $A_0$ is integrable and its extended log expectation is at most $I/q+\mathbb E g(W)$. At zero the negative log part is infinite before subtraction.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)
- [Conditional information from marginal kernels](conditional-information-from-marginal-kernels.md)

## Proof depends on

- [Smoothed and exact Gaussian density bounds with the product reference](actual-row-smoothed-and-exact-bounds.md)
- [Conditional KL identity under independence of the signal and the Gaussian rows](conditional-kl-identity-for-independent-gaussian-rows.md)

## Proof outline

Apply the product-reference estimate to the same actual-row law and selected family. The independent $(S,X)$ marginal allows the conditional KL identity to replace the product-reference divergence in each conclusion. This leaves the density and convergence clauses unchanged and transfers the finiteness, entropy and logarithmic bounds. It does not use a general conditional chain rule or make an assertion for a correlated signal–row marginal.

## Sources

- [Fixed-release named Lean theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/ConditionalInfo.lean#L295-L361), `OAI.CurrentProjection.actualRowSourceMain`, and its [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json). The [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) include the `GaussianReplacement` challenge.
- [Pinned source statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L468-L488)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md)
- [Accompanying manuscript: Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf) (unrefereed background).
- [Pinned model and normalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L181-L210)
