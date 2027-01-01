# Uniform sweep locations give a truncated linear density

**Lemma (Durrett and Schweinsberg, Example 2.4).** Let $L>0$, $s\in(0,1]$, and $\alpha,\beta>0$. Let $\ell$ be Lebesgue measure on $[-L,L]$ and let $\delta_a$ denote unit mass at $a$. Set $\mu=\alpha(\ell\otimes\delta_s)$ and define $r:[-L,L]\to[0,\infty)$ by $r(x)=\beta|x|$. Define the measure $\eta$ on $(0,1]$ by its upper tails: for $0<y\le 1$,

$$
\eta([y,1])=\int_{[-L,L]\times[0,1]} u\,\mathbf{1}\{\exp(-r(x)/u)\ge y\}\,\mu(d(x,u)),
$$

where the integrand is zero at $u=0$. Define the sweep contribution $\Lambda_0$ to the coalescent measure $\Lambda=\delta_0+\Lambda_0$ by $\Lambda_0(dy)=y^2\eta(dy)$ on $(0,1]$ and $\Lambda_0(\{0\})=0$. Then $\eta$ has Lebesgue density $2\alpha s^2/(\beta y)$ on $[\exp(-\beta L/s),1]$ and zero elsewhere in $(0,1]$. The density of $\Lambda_0$ with respect to Lebesgue measure on $[0,1]$ is

$$
h_L(y)=\frac{2\alpha s^2}{\beta}\,y\,\mathbf{1}_{[\exp(-\beta L/s),\,1]}(y).
$$

## Depends on

- [The Λ-coalescent on the natural numbers](../../../coalescent-theory/multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Sources

- R. Durrett and J. Schweinsberg, A coalescent model for the effect of advantageous mutations on the genealogy of a population, Stochastic Process. Appl. 115 (2005), 1628–1657, Section 2.3, Example 2.4 (pp. 7–8 of the arXiv version). <https://arxiv.org/abs/math/0411071>
