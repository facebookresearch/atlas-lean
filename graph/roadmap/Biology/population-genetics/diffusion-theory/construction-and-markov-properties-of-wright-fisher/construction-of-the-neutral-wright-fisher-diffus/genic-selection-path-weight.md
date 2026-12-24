# Genic selection weight of a frequency path

Let $z : [0,\infty) \to [0,1]$ be a continuous allele-frequency path. For a scaled genic selection coefficient $\alpha \in \mathbb R$ and a time $t \ge 0$, define the weight of the path up to $t$ by

$$W^\alpha_t(z) = \exp\!\left(\alpha\bigl(z(t)-z(0)\bigr) - \frac{\alpha^2}{2}\int_0^t z(s)\bigl(1-z(s)\bigr)\,ds\right).$$

The integral is with respect to time, not the increments of $z$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. G. Schraiber, [*A path integral formulation of the Wright–Fisher process with genic selection*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3932315/#FD6), *Theoretical Population Biology* 92 (2014), 30–35, §2.2, equation (3) in the author manuscript. The endpoints denoted by $x$ and $y$ there are $z(0)$ and $z(t)$.
