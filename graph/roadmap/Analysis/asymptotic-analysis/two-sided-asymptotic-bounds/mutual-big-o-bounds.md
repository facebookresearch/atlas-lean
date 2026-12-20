# Mutual big O bounds

For functions $f,g$ on the same filtered domain with normed values, $f=Θ_L(g)$ means both $f=O_L(g)$ and $g=O_L(f)$. Here $L$ is a filter on their common domain, and $u=O_L(v)$ means that some nonnegative real constant $C$ bounds $‖u(x)‖$ by $C‖v(x)‖$ eventually along $L$.

Source: Mathlib, [`Asymptotics.IsTheta`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/Defs.lean#L154 "Asymptotics.IsTheta").
