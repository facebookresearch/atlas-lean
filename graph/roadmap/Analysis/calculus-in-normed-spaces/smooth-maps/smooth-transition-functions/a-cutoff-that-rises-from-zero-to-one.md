# A cutoff that rises from zero to one

Put $h(t)=0$ for $t≤0$ and $h(t)=\exp(-1/t)$ for $t>0$. The real transition function is $x↦h(x)/(h(x)+h(1-x))$.

Source: Mathlib, [`Real.smoothTransition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147 "Real.smoothTransition").
