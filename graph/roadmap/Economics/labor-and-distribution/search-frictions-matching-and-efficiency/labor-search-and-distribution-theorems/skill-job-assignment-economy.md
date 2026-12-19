# Assignment economy of worker skills to jobs

An assignment economy matches a distribution of worker skills to a distribution of job types, with output depending on the pair; competitive wages and stable assignments are characterized by no-blocking inequalities.

**Setting.** Worker skills lie in $S\subseteq\mathbb{R}$ with distribution $\mu$, job types lie in $X\subseteq\mathbb{R}$ with distribution $\nu$, and both have total mass $1$. A pair $(s,x)$ produces output $f(s,x)\in\mathbb{R}$, with $f$ measurable and bounded on $S\times X$.

**Definition (Assignment and stability).** An assignment is a probability measure $\pi$ on $S\times X$ with marginals $\mu$ and $\nu$; it is deterministic if $\pi$ is concentrated on the graph of a measure-preserving map $\sigma:S\to X$. A wage schedule $w:S\to\mathbb{R}$ and job payoff $v:X\to\mathbb{R}$ support $\pi$ if

$$
w(s)+v(x)\ge f(s,x)\ \text{for all }(s,x),\qquad w(s)+v(x)=f(s,x)\ \text{for }\pi\text{-almost every }(s,x).
$$

The triple $(\pi,w,v)$ is then a competitive (stable) assignment: no worker-job pair can both gain by rematching.

**Definition (Sorting conditions).** The function $f$ is supermodular if for all $s\le s'$ and $x\le x'$

$$
f(s',x')+f(s,x)\ge f(s',x)+f(s,x'),
$$

and, when $f>0$, log-supermodular if $\log f$ is supermodular. The assignment $\pi$ is positively assortative if its support contains no pairs $(s,x),(s',x')$ with $s<s'$ and $x>x'$, and negatively assortative if it contains no pairs with $s<s'$ and $x<x'$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sattinger (1993), Assignment models of the distribution of earnings, Journal of Economic Literature 31, 831-880.
- [Becker (1973), A Theory of Marriage: Part I, Journal of Political Economy 81, 813-846](https://doi.org/10.1086/260084) (frictionless sorting benchmark)
- [Costinot and Vogel (2010), Matching and Inequality in the World Economy, Journal of Political Economy 118, 747-786](https://doi.org/10.1086/655858) (log-supermodular assignment)
