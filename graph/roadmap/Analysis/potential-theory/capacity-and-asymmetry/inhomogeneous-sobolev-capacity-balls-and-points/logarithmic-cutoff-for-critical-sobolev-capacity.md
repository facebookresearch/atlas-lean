# Logarithmic cutoff for critical Sobolev capacity

**Definition (Kinnunen, §4.2, Remark 4.13, p. 100).** Let $n\ge 2$ be an integer, $x\in\mathbb R^n$, and $0<r\le\tfrac12$. Write $B(x,s)$ for the open Euclidean ball of radius $s>0$ centered at $x$, $|y-x|$ for Euclidean distance, and $\log$ for the natural logarithm. The logarithmic cutoff for $B(x,r)$ is the function $u_{x,r}:\mathbb R^n\to\mathbb R$ given by

$$
u_{x,r}(y)=\begin{cases}
1, & y\in B(x,r),\\
\dfrac{\log(1/|y-x|)}{\log(1/r)}, & y\in B(x,1)\setminus B(x,r),\\
0, & y\notin B(x,1).
\end{cases}
$$

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Remark 4.13, p. 100](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103).
