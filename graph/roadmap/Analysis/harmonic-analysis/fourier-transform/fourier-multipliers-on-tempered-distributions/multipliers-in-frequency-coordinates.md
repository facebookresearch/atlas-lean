# Multipliers in frequency coordinates

Let $E$ be a finite-dimensional real inner product space with its Borel sets and let $F$ be a complex normed space. For a symbol $g:E→ℂ$, its multiplier is the continuous linear operator on $F$-valued tempered distributions obtained by applying the Fourier transform, then the multiplication operator associated to $g$, then the inverse Fourier transform. This definition is made for every $g$, not only for symbols of temperate growth.

Source: Mathlib, [`TemperedDistribution.fourierMultiplierCLM`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/FourierMultiplier.lean#L142 "TemperedDistribution.fourierMultiplierCLM").

## Remarks

The source's claims beyond the statement above. For a tempered distribution $u$ and a Schwartz test function $φ$, multiplication by $g$ is evaluated by applying $u$ to the test obtained from $φ$ by the test-space multiplication operator. When $g$ has temperate growth that test is $x↦g(x)φ(x)$; otherwise the test-space operator is defined to be zero. Thus the multiplier definition imposes no growth hypothesis on $g$.

Sources: Mathlib, [`TemperedDistribution.smulLeftCLM_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L252 "TemperedDistribution.smulLeftCLM_apply_apply"), [`SchwartzMap.smulLeftCLM_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L744 "SchwartzMap.smulLeftCLM_apply_apply"), [`SchwartzMap.smulLeftCLM`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L734 "SchwartzMap.smulLeftCLM").
