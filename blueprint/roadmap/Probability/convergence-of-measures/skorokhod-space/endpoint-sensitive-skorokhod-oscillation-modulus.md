# Endpoint-sensitive Skorokhod oscillation modulus

Let $(E,d)$ be a metric space, let $0<\delta<T$, and let $x:[0,T]\to E$ be càdlàg. For a nonempty interval $I\subseteq[0,T]$, write

$$\operatorname{osc}(x,I)=\sup_{s,t\in I}d(x(s),x(t)).$$

For a partition $\pi=(0=t_0<t_1<\dots<t_k=T)$, take $I_i=[t_{i-1},t_i)$ for $i<k$ and $I_k=[t_{k-1},T]$. The **endpoint-sensitive modulus** is

$$w'_T(x,\delta)=\inf_{\pi}\ \max_{1\le i\le k}\operatorname{osc}(x,I_i),$$

where every gap $t_i-t_{i-1}$, including the last one, must be strictly greater than $\delta$. The one-interval partition is admissible. The oscillations are finite: the one-sided limits and right continuity give a neighborhood of each time on which the image is bounded, and finitely many such neighborhoods cover $[0,T]$.

Closing the last interval is a genuine change of convention. For the two-state path $x(t)=0$ for $t<T$ and $x(T)=1$, every admissible partition costs $1$ in the discrete metric because its last interval contains both values. A version that makes the last interval half-open instead gives $0$ for this path. Ethier–Kurtz use half-open intervals on $[0,\infty)$ and let the final partition point reach or pass the horizon; their modulus is not the closed-final-interval definition above.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 3, §6, p. 122, equation (6.2), for the half-open convention from which this variant differs.
