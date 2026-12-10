# Reduction from the uniform integral bound

Fix a finite ground set $X$. Suppose that for every integer $r\ge 1$ and every nonempty family $H$ of
subsets of $X$, each of size at most $r$, with $\varnothing\notin H$, the following bound holds:

$$
\sup\{p\in(0,1):\mu_p(\langle H\rangle)\le 1/2\}
\le 6q_c(\langle H\rangle)\log_2(2r).
$$

Here $\mu_p$ is the $p$-biased product measure, $\langle H\rangle$ is the upward closure of $H$,
and the supremum is in $[0,1]$. Then every increasing family $\mathcal F$ on $X$ whose largest
minimal member has size $\ell\ge 2$ satisfies

$$
p_c(\mathcal F)\le \frac{12}{\ln 2}\,q_f(\mathcal F)\ln\ell.
$$

## Expansion

Derived here, not stated by the cited sources: the implication itself; the source states the
assumed bound. Take $H$ to consist of the minimal members of $\mathcal F$. Finiteness gives
$\langle H\rangle=\mathcal F$; the rank condition ensures that $H$ is nonempty and does not contain
the empty set. The half-probability point lies in $(0,1)$ and is admissible for the supremum on the
left. Use the [cover comparison](q-c-le-q-f.md) and $\log_2(2\ell)=\ln(2\ell)/\ln 2$:
$\ln(2\ell)\le 2\ln\ell$, with equality at $\ell=2$. This yields the [coefficient](k.md).

## Sources

- Bryan Park and Jan Vondrák, [*A simple proof of the non-uniform Kahn–Kalai conjecture*](https://arxiv.org/abs/2306.12576v1), arXiv:2306.12576v1, §2.3, pp. 5–6: the bound $p_c\le 6q_c\log(2\ell)$ for $\ell$-bounded families, with logarithms to base 2 (footnote 1, p. 1).
