# IBD sharing under a variable population size

Let $N(g) \ge 1$ be the haploid population size in generation $g \ge 1$ before the present,
with $N(g) = N_a$ for all $g > G$. In each generation $j \ge 1$, let $C_j$ be the event that
the two lineages find a common parent. Assume the events $C_j$ are independent and
$\mathbb P(C_j) = 1/N(j)$. Let $g_{\mathrm{mrca}}$ be the first $j \ge 1$ for which $C_j$
occurs (with the null event of no such generation represented by $g_{\mathrm{mrca}} = 0$).
For each $g \ge 1$, conditional on $g_{\mathrm{mrca}} = g$, assume the length $L$ in cM of the
shared segment around the site has the Erlang-2 law with rate $g/50$ per cM.

Then for every $g \ge 1$,

$$\mathbb P(g_{\mathrm{mrca}} = g) = \frac{1}{N(g)} \prod_{j=1}^{g-1}\Bigl(1 - \frac{1}{N(j)}\Bigr). \tag{5}$$

For $u \le v$, the probability that the shared segment length is in $[u, v]$ is

$$\mathbb P(L \in [u, v]) = \phi_1 + \phi_2, \tag{6}$$

$$\phi_1 = \sum_{g=1}^{G} \Bigl(\prod_{j=1}^{g-1}\bigl(1 - \tfrac{1}{N(j)}\bigr)\Bigr)\frac{1}{N(g)} \int_u^v \mathrm{Erl}_2\bigl(l; \tfrac{g}{50}\bigr)\,dl,$$

$$\phi_2 = \frac{1}{N_a}\prod_{j=1}^{G}\Bigl(1 - \frac{1}{N(j)}\Bigr) \sum_{g=G+1}^{\infty}\Bigl(1 - \frac{1}{N_a}\Bigr)^{g-G-1} \int_u^v \mathrm{Erl}_2\bigl(l; \tfrac{g}{50}\bigr)\,dl,$$

an exact finite sum and geometric tail for this discrete-generation model.

## Depends on

- [Erlang-2 kernel of IBD spanning segment lengths](spanning-length-kernel.md)

## Expansion

Equation (5) is the probability that the two lineages fail to coalesce in each of generations $1, \dots, g-1$ and coalesce in generation $g$. Conditioning on $g_{\mathrm{mrca}}$ and splitting the sum at $G$ gives (6); after $G$ the coalescence probability is constant, so the tail is geometric.

## Sources

- P. F. Palamara, T. Lencz, A. Darvasi and I. Pe'er, *Length distributions of identity by descent reveal fine-scale demographic history*, Am. J. Hum. Genet. 91 (2012), 809–822, <https://doi.org/10.1016/j.ajhg.2012.08.030>, PMCID PMC3487132 (Material and Methods, equations (2), (5) and (6)).
