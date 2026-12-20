# Little o measured by neighbourhood gauges

Let $K$ carry an extended norm and act by scalars on pointed topological spaces $E,F$ with zeros. For $f:A→E$, $g:A→F$ and a filter $L$ on $A$, the topological little-o relation requires the following. For each neighbourhood $U$ of zero in $E$, there is a neighbourhood $V$ of zero in $F$ such that for every positive finite real $ε$, eventually along $L$ the extended gauge of $f(x)$ relative to $U$ is at most $ε$ times the extended gauge of $g(x)$ relative to $V$, with gauges taken over $K$. The extended gauge measures the infimum of extended norms of scalars whose dilates of the neighbourhood contain the vector; its value may be infinite.

Source: Mathlib, [`Asymptotics.IsLittleOTVS`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/TVS.lean#L89 "Asymptotics.IsLittleOTVS").
