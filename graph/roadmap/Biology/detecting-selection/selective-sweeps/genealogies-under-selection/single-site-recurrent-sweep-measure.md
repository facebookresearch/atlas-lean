# Single-site recurrent sweeps give an atomic Λ-measure

**Lemma (Durrett and Schweinsberg, Example 2.3).** Let $L>0$, $z\in[-L,L]$, $s\in(0,1]$, and $\alpha>0$. Let $r:[-L,L]\to[0,\infty)$ be bounded and continuous, with $r(0)=0$, nonincreasing on $[-L,0]$, and nondecreasing on $[0,L]$. Write $\delta_a$ for unit mass at $a$ and set $\mu=\alpha\delta_{(z,s)}$. Define the measure $\eta$ on $(0,1]$ by its upper tails: for $0<y\le 1$,

$$
\eta([y,1])=\int_{[-L,L]\times[0,1]} u\,\mathbf{1}\{\exp(-r(x)/u)\ge y\}\,\mu(d(x,u)),
$$

where the integrand is zero at $u=0$. Form the coalescent measure $\Lambda=\delta_0+\Lambda_0$ on $[0,1]$ by setting $\Lambda_0(dy)=y^2\eta(dy)$ on $(0,1]$ and $\Lambda_0(\{0\})=0$. Then, with $p=\exp(-r(z)/s)$,

$$
\eta=s\alpha\delta_p,\qquad \Lambda=\delta_0+s\alpha p^2\delta_p.
$$

## Depends on

- [The Λ-coalescent on the natural numbers](../../../coalescent-theory/multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Sources

- R. Durrett and J. Schweinsberg, A coalescent model for the effect of advantageous mutations on the genealogy of a population, Stochastic Process. Appl. 115 (2005), 1628–1657, Section 2.3, Example 2.3 (p. 7 of the arXiv version). <https://arxiv.org/abs/math/0411071>
