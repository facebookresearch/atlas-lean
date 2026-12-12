# Endres-Wingreen theorem: maximum-likelihood estimation from a single receptor's binding history halves the asymptotic normal variance of the Berg-Purcell estimate

Estimating a constant ligand concentration by maximum likelihood from a single receptor's binding history gives an asymptotically normal estimate whose asymptotic normal variance is half that of the classical time-averaging estimate of Berg and Purcell.

Let a single receptor bind ligand at rate $k_+c$ when unbound and unbind at rate $k_->0$ when bound, with $k_+>0$ and $c>0$ constant, observed continuously on $[0,T]$, and condition on the initial state (if the initial state has the stationary law, the extra likelihood factor is bounded and does not affect the limits below). Let $n$ be the number of binding events and $T_u$ the time spent unbound in $[0,T]$; the conditional likelihood is proportional to $(k_+c)^{n}e^{-k_+cT_u}$, maximized at $\hat c=n/(k_+T_u)$ when $n\ge1$ and $T_u>0$; on the remaining paths set $\hat c=0$, an arbitrary completion. Let $\bar n_T=T\,k_+c\,k_-/(k_+c+k_-)$ be the asymptotic mean number of bindings, and let $\hat c_{\mathrm{occ}}$ be the estimate obtained by inverting the time-averaged occupancy $T^{-1}\int_0^T\mathbf 1\{\text{bound}\}\,dt$ through $q(c)=k_+c/(k_+c+k_-)$ when that fraction lies in $(0,1)$, and set $\hat c_{\mathrm{occ}}=0$ otherwise.

**Theorem (Endres and Wingreen, 2009).** Under the hypotheses above, as $T\to\infty$, the completed paths have probability tending to zero, so the limits below do not depend on the completion, and both estimates are asymptotically normal, with:

$$
\sqrt{\bar n_T}\Bigl(\frac{\hat c}{c}-1\Bigr)\ \xrightarrow{d}\ \mathcal N(0,1),\qquad \sqrt{\bar n_T}\Bigl(\frac{\hat c_{\mathrm{occ}}}{c}-1\Bigr)\ \xrightarrow{d}\ \mathcal N(0,2).
$$

The statement is about limiting laws: for each finite $T$ the second moment of $\hat c$ is infinite, because the event of a single early binding followed by binding until time $T$ has density positive near $T_u=0$. The Fisher information per binding event for $c$ is $c^{-2}$, so the first limit attains the Cramer-Rao scale; bound durations carry no information about $c$, which is why the time-averaging estimate is less efficient.

## Depends on

None.

## Proof depends on

- [Tendsto In Distribution multivariate clt](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-multivariate-clt.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state receptor, its binding history and the conditional likelihood; sufficiency of (n, T_u).
2. Renewal structure: unbound intervals are independent exponentials with rate k_+ c, and n/T converges almost surely.
3. Central limit theorem with a random number of terms and the delta method for both estimates.
4. Fisher information, the Cramer-Rao scale and the comparison factor two.

## Sources

- [R. G. Endres and N. S. Wingreen, *Maximum likelihood and the single receptor*, Physical Review Letters 103 (2009), 158101.](https://doi.org/10.1103/PhysRevLett.103.158101)
