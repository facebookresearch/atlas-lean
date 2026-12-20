# A derivative-ratio limit transfers to the quotient

Let $a<b$ be real. Suppose $f,g:ℝ→ℝ$ have derivatives $u(x),v(x)$ at each $x∈(a,b)$ and $v(x)≠0$ throughout that interval. Assume $f$ and $g$ both tend to zero as $x↓a$. L’Hôpital’s rule here is a statement about an arbitrary filter $L$ on $ℝ$: if $u(x)/v(x)$ tends to $L$ as $x↓a$, then so does $f(x)/g(x)$. Division is total, with $y/0=0$ for every real $y$. No derivative at $a$ is required.

Source: Mathlib, [`HasDerivAt.lhopital_zero_right_on_Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LHopital.lean#L54 "HasDerivAt.lhopital_zero_right_on_Ioo").
