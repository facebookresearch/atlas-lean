# Van Kampen cocones

Let $c$ be a cocone on a diagram $F:J\to C$. It is van Kampen if the following test holds for every diagram $G:J\to C$, cocone $d$ on $G$, natural transformation $u:G\to F$ whose naturality squares are pullbacks, and arrow $v$ from the vertex of $d$ to that of $c$ commuting with the cocone legs. The cocone $d$ is colimiting if and only if for every object $j$ of $J$ the square formed by $u_j$, $v$ and the two legs at $j$ is a pullback.

Source: Mathlib, [`CategoryTheory.IsVanKampenColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/VanKampen.lean#L54 "CategoryTheory.IsVanKampenColimit").
