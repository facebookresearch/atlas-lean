# Zero endpoint modulus and separated jumps

Let $(E,d)$ be a finite metric space, $0<\delta<T$, and $x:[0,T]\to E$ a càdlàg path. Write $J=\{s\in(0,T]:x(s-)\ne x(s)\}$ for its jump times, including a jump at $T$ if there is one. For the endpoint-sensitive modulus, the following are equivalent:

- $w'_T(x,\delta)=0$;
- every jump lies in $(\delta,T-\delta)$, and consecutive jump times are strictly more than $\delta$ apart.

When $E$ has at least two points, let $\rho=\min_{a\ne b}d(a,b)>0$. If the jump condition fails, then $w'_T(x,\delta)\ge\rho$. For a one-point space the path is constant, so both conditions hold without defining $\rho$.

**Proof.** In a finite metric space, a one-sided limit forces the path to be constant sufficiently close to that time on the corresponding side. Right continuity gives the value on the right, and the left limit gives the value on the open interval to the left. Consequently each point of $[0,T]$ has a neighborhood containing no jump other than possibly at the point itself. An infinite set of jump times would have an accumulation point in $[0,T]$, so $J$ is finite.

On a half-open interval $[a,b)$ the oscillation is zero exactly when there is no jump in $(a,b)$. On $[a,T]$ it is zero exactly when there is no jump in $(a,T]$. Indeed, without those jumps the restriction is continuous, hence constant on the connected interval because $E$ is discrete. A jump at an included time has different left-hand and current values, both taken by the path on the interval. A jump at the left end does not count for either restriction.

Thus an admissible partition has cost zero exactly when all jumps are among its interior cut points. The strict gap condition then bounds the first jump away from $0$, the last jump away from $T$, and successive jumps away from each other, in each case by more than $\delta$. Conversely, if the jumps have this separation, using precisely the jumps as interior cut points gives an admissible partition of cost zero. With no jumps this is the one-interval partition. Every nonzero cost is at least $\rho$, so the infimum cannot be zero without a zero-cost partition.

For two states at distance $1$, a single jump in $(\delta,T-\delta)$ gives zero modulus. The pulse $\mathbf 1_{[1,1+1/m)}$ on $[0,3]$ gives modulus $1$ for $m\ge 1$ and $1/m\le\delta<3$. With $T=1$ and $\delta=1/5$, a jump at $9/10$ also gives modulus $1$, since the last gap would be too short.

## Depends on

- [Endpoint-sensitive Skorokhod oscillation modulus](endpoint-sensitive-skorokhod-oscillation-modulus.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 3, §6, pp. 122–123, for separated jumps of step functions and the half-open modulus. The strict endpoint conditions above follow from the closed-final-interval definition on this roadmap.
