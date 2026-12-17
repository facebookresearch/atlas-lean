# A clock turns polynomial transition tracking into reachability

Fix a deterministic Turing machine with finitely many states labeled by distinct positive integers and a two-sided decimal tape with blank digit $0$ and scanned cell $0$. Each tape has only finitely many nonblank cells. Encode a configuration by the integer triple consisting of the number with digits from cells $0,1,2,\ldots$ in increasing order of significance, the number with digits from cells $-1,-2,\ldots$ in increasing order of significance, and the state label. Let $\Delta$ be one machine step on encoded configurations, fixing every halting configuration. For a nonnegative integer $k$ and a block $a=(a_{-k},\ldots,a_k)$ of decimal digits, let $H_a$ be the set of encoded halting configurations whose tapes agree with $a$ in cells $-k,\ldots,k$.

Let $m\ge 0$ be an integer, $v_0\in\mathbb R^m$, $0<\varepsilon\le 1/4$, and $p:\mathbb R\times\mathbb R^3\times\mathbb R^m\to\mathbb R^{3+m}$ be a real polynomial map. Assume that for every encoded configuration $x$, the solution of $(u',v')=p(\tau,u,v)$ with $(u(0),v(0))=(x,v_0)$ exists for all $\tau\ge 0$ and satisfies $\lVert u(\tau)-\Delta^j(x)\rVert_2<\varepsilon$ whenever $j$ is a nonnegative integer and $\tau\in[j,j+1/2]$. Here $\Delta^0$ is the identity, and $\lVert\cdot\rVert_2$ is the Euclidean norm.

Then, for every encoded configuration $x$ and every $0<\delta<1/2$, the forward trajectory of the autonomous polynomial system $(\omega',u',v')=(1,p(\omega,u,v))$ on $\mathbb R\times\mathbb R^3\times\mathbb R^m$ from $(0,x,v_0)$ meets the open set

$$
\left(\bigcup_{j=0}^{\infty}(j,j+\delta)\right)\times\left(\bigcup_{h\in H_a} B_\varepsilon(h)\right)\times\mathbb R^m
$$

if and only if the machine started in the configuration encoded by $x$ halts with the prescribed block $a$. Here $B_\varepsilon(h)$ is the open Euclidean ball of radius $\varepsilon$ centered at $h$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert Cardona, Eva Miranda, and Daniel Peralta-Salas, "Turing universality of the incompressible Euler equations and a conjecture of Moore", International Mathematics Research Notices 2022(22), 2022, doi:10.1093/imrn/rnab233; arXiv:2104.04356v1, Section 3, proof of Proposition 3.2, pp. 5–6.
