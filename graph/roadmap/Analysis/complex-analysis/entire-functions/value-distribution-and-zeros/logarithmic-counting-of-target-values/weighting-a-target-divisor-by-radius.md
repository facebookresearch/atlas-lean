# Weighting a target divisor by radius

Let $K$ be a proper nontrivially normed field, $E$ a normed $K$-space and $f:K\to E$. For a finite target $a\in E$, the logarithmic counting function applies radial logarithmic counting to the positive part of the divisor of $f-a$ on $K$. For the target $\infty$, it uses the negative part of the divisor of $f$ instead. At $r>0$, a multiplicity $m$ at $0<|z|\leq r$ contributes $m\log(r/|z|)$, and one at zero contributes $m\log r$. The positive and negative parts take respectively $\max(D(z),0)$ and $\max(-D(z),0)$ from the signed order $D(z)$; $r$ is a real radius parameter. Proper means closed balls in $K$ are compact.

Source: Mathlib, [`ValueDistribution.logCounting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ValueDistribution/LogCounting/Basic.lean#L351 "ValueDistribution.logCounting").
