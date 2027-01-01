# Translation signs from three reflections

Let $u,v\in\mathbb C$ be linearly independent over $\mathbb R$, and put $\Lambda=\mathbb Zu+\mathbb Zv$. Suppose a meromorphic function $f$ on $\mathbb C$, not identically zero, satisfies

$$
f(-z)=a f(z),\qquad f(u-z)=b f(z),\qquad f(v-z)=d f(z)
$$

for signs $a,b,d\in\{-1,1\}$. All equalities are identities of meromorphic functions. Then the translation sign is a character of $\Lambda$: there is a unique map $\chi:\Lambda\to\{-1,1\}$ with $f(z+t)=\chi(t)f(z)$ for every $t\in\Lambda$, it satisfies $\chi(t+t')=\chi(t)\chi(t')$ for $t,t'\in\Lambda$, and

$$
\chi(mu+nv)=(ab)^m(ad)^n\qquad(m,n\in\mathbb Z).
$$

## Depends on

- [Meromorphic function on a region](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Lattice-periodic functions](../../is-lattice-periodic.md): the lattice spanned by two independent complex numbers.

## Expansion

Compose each shifted reflection with reflection about zero. Account for inverse translations and the nonzero hypothesis in the uniqueness assertion. Check the source for the period conventions before formalization.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008. The result is derived here from the stated hypotheses.
