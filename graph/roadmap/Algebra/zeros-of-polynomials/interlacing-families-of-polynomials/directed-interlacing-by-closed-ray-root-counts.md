# Directed interlacing by closed-ray root counts

**Lemma (Savage–Visontai, proof of Lemma 2.5).** Let $f,g\in\mathbb R[x]$ be nonzero real-rooted polynomials of degrees $d$ and $e$. List their roots in nonincreasing order, with multiplicity, as $r_1,\ldots,r_d$ and $s_1,\ldots,s_e$, respectively. For $h=f$ or $h=g$ and $t\in\mathbb R$, let $N_h(t)$ be the number of roots of $h$ in $[t,\infty)$, counted with multiplicity.

The conditions $d\le e\le d+1$, $s_i\ge r_i$ for $1\le i\le d$, and $r_i\ge s_{i+1}$ for $1\le i\le d$ with $i+1\le e$ hold if and only if

$$
0\le N_g(t)-N_f(t)\le 1 \qquad\text{for every }t\in\mathbb R.
$$

## Depends on

- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), for the root lists.
- [Real interlacing](../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/real-interlaces.md), for the root order when $e=d+1$.

## Sources

- Carla D. Savage and Mirkó Visontai, [*The $s$-Eulerian polynomials have only real roots*](https://doi.org/10.1090/S0002-9947-2014-06256-9), *Transactions of the American Mathematical Society* **367** (2015), no. 2, 1441–1466. [arXiv:1208.3831v3](https://arxiv.org/pdf/1208.3831v3), §2.4, (2.4), p. 5, fixes the root order; the proof of Lemma 2.5, p. 6, gives the signed closed-ray criterion.
