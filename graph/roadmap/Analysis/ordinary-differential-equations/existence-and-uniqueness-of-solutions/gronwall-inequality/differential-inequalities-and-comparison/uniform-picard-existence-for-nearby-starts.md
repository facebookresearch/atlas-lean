# Uniform Picard existence for nearby starting times and states

**Lemma (Teschl, proof of Theorem 2.9, §2.4, p. 44).** Let $U\subseteq\mathbb R\times\mathbb R^n$ be open, and let $f:U\to\mathbb R^n$ be continuous and locally Lipschitz in the state, uniformly in time. Write $\overline B_r(w)$ for the closed ball of radius $r$ centered at $w$. For each $(c,z)\in U$, there are $\varepsilon,\delta>0$ such that the compact cylinder $V=[c-\varepsilon,c+\varepsilon]\times\overline B_\delta(z)$ lies in $U$ and has the following property. For every $a$ with $|a-c|\le\varepsilon/2$ and every $x\in\overline B_{\delta/2}(z)$, the initial value problem $u'(t)=f(t,u(t))$, $u(a)=x$, has a solution on $[a-\varepsilon/2,a+\varepsilon/2]$ with values in $\overline B_{\delta/2}(x)$. The time and state radii are independent of $(a,x)$.

For a common interval of starting and observation times, take $I=[c-\varepsilon/4,c+\varepsilon/4]$. If $a,t\in I$, then $|t-a|\le\varepsilon/2$, so the solution starting at any $x\in\overline B_{\delta/2}(z)$ is defined at $t$. Its values stay in $\overline B_\delta(z)$ because the center moves by at most $\delta/2$ and the recentered ball has radius $\delta/2$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): the outer cylinder is compact.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=55), author-hosted preliminary version, AMS GSM 140, §2.4, p. 44, first paragraph of the proof of Theorem 2.9: the half-size cylinder about a nearby start, obtained from the local existence construction of Theorem 2.2.
