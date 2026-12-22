# The Catalan generating series

The Catalan generating series is the formal power series over the natural numbers whose coefficient of degree $n$ is the $n$th Catalan number $C_n$, where $C_0=1$ and $C_{n+1}=\sum_{i=0}^{n}C_i C_{n-i}$.

Source: Mathlib, [`PowerSeries.catalanSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Catalan.lean#L36 "PowerSeries.catalanSeries").
