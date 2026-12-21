# Exact donor ancestry and its constant-rate limit

For every integer $t\ge 0$ and real $m\in[0,1]$, the [donor-edge weight](donor-weight.md)
in the [repeated-pulse graph](pulse-graph.md) satisfies

$$
w_t(m)=v(A_t,B_0)=1-(1-m)^t,
$$

where $v(X,c)$ is the [probability of visiting](visit.md) $c$ from $X$. The target is
always the oldest donor $B_0$. The formula includes $t=0$, with the zeroth power
equal to one even when $m=1$.

For all real rates $\mu\ge 0$ and times $s\ge 0$, there is a proportion $p\in[0,1]$ such that

$$
p=1-e^{-\mu s},\qquad w_1(p)=p,\qquad
\lim_{\substack{K\to\infty\\K\in\mathbb N,\ K>\mu}}
  w_{\lfloor Ks\rfloor}(\mu/K)=p.
$$

Only positive integers $K>\mu$ enter the limit, so each pulse proportion lies in $[0,1]$.
Zero rate and zero time are included. The comparison with one pulse concerns this
one edge weight, not the graph, the distribution of genealogies or the collection of
$f$-statistics. No scaling of drift lengths is specified.

## Sources

- For background on population structure and $f$-statistics only, see [B. M. Peter's summary of *Admixture, Population Structure, and F-Statistics*](https://bpeter.org/publications/#admixture-population-structure-and-f-statistics) (*Genetics*, 2016). The graph and limit here are a local example, not a result attributed to that paper.
