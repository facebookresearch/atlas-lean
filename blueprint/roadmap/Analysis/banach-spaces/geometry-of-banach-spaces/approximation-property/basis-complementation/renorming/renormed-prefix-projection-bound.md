# Sharp bounds for the renormed prefix projections

Each canonical projection on $F_W$ satisfies $\|T_k\|\le C_k=\lambda(1+\delta_k)$.

## Proof sketch

For $\eta\in W$, $BT_k\eta=S_k\eta$ has norm at most $C_k$. If $\ell\le k$, then $S_\ell T_k\eta=S_\ell\eta$ has norm at most $C_\ell\le C_k C_\ell$; if $\ell>k$, this prefix equals $S_k\eta$ and has norm at most $C_k\le C_k C_\ell$. Consequently $T_kW\subseteq C_kW$. Applying the defining infimum of the gauge gives $p_W(T_k\eta)\le C_k p_W(\eta)$.

## Depends on

- [The coordinate basis survives the renorming](renormed-coordinate-basis.md)

## Proof depends on

- [The controlled renorming disk](controlled-renorming-disk.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Equation(4) and its proof, printed p. 7.
