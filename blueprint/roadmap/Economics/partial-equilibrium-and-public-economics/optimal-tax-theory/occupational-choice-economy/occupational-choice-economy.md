# The occupational choice economy

There are $K$ consumption goods and $I + 1$ occupations $0, 1, \dots, I$, occupation $0$ being non-participation; hours
are fixed at one once an occupation is chosen, and occupations pay distinct wages. A continuum of individuals of measure
one is indexed by $n$ in a set $\mathcal{N}$ with distribution $\mu$. Individual $n$ chooses a consumption vector $c$
and an occupation $i$ to maximize a utility $u^n(c, i)$ subject to $\bar q \cdot c \le m_i$, where $\bar q$ are consumer
prices of goods and $m = (m_0, \dots, m_I)$ are after-tax incomes in the occupations. Write $q = (\bar q, m)$ for the
after-tax price vector, $p$ for the producer prices of goods and wages, and $q - p$ for the tax rates. Encoding the
occupation choice as the vector $d^n = -e_{i+1} \in \mathbb{R}^{I+1}$, individual $n$'s net demand is
$x^n(q) = (c^n, d^n)$, maximizing $u^n$ subject to $q \cdot x \le 0$, with indirect utility $V^n(q)$.

Aggregate demand is $X(q) = \int x^n(q)\,d\mu(n)$, and social welfare is $V(q) = \int \lambda(n)\,V^n(q)\,d\mu(n)$ for
nonnegative weights $\lambda(n)$. The government chooses $q$ to maximize $V(q)$ subject to
$g(X(q) + E) \le 0$, where $E$ is an exogenous vector of public expenditures and $g$ is a production function with constant
returns to scale (or with pure profits fully taxed); producer prices are $p = Dg(X(q) + E)$, which presumes $g$ normalized so that its gradient
is the producer price vector.

*Assumption 1*: each individual has strictly convex preferences over consumption vectors $c$ for each occupation (occupations are discrete), regular enough that $x^n$ is continuous and
differentiable at every $q$ at which $n$ is not indifferent between two or more occupations; and for every $q \gg 0$ the set
of individuals indifferent between two or more occupations has $\mu$-measure zero.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Emmanuel Saez, "Direct or indirect tax instruments for redistribution: short-run versus long-run", *Journal of Public Economics* 88(3–4) (2004), 503–518, <https://doi.org/10.1016/S0047-2727(02)00222-0>, Section 3.1 (the model) and Section 3.2.1, Assumption 1. The source states strict convexity of preferences and $p = Dg(X(q) + E)$ without qualification; this page reads the first for consumption within each occupation and the second as presuming a normalization of $g$.
