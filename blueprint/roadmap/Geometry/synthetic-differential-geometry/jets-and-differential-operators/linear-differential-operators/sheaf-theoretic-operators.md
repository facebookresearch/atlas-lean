# Sheaf-theoretic and bundle-theoretic operators agree

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $E,F$ be locally trivial KL vector bundles over a manifold $M$. Retain
Kock's softness assumptions: for every order and generalized base point,
each section jet of $E$ extends to a global section; every global section
vanishing on $M_k(x)$ is a finite sum of terms
$(\phi_0\cdots\phi_k)h$, each with $\phi_i(x)=0$ and $h$ a global section.
Assume the same two conditions for $F$.

A sheaf-theoretic operator of order at most $k$ is an $R$-linear morphism
$D:\Gamma(E)\to\Gamma(F)$ whose value $D(s)(x)$ depends only on the
restriction $s|_{M_k(x)}$. Then bundle-theoretic linear operators and these
operators correspond bijectively:
$$
\widetilde d(s)(x)=d(s|_{M_k(x)}),\qquad
d_x(j)=D(\widetilde j)(x),
$$
where $\widetilde j$ is any global extension of $j$.
The order condition makes the latter independent of the extension.

Writing $[D,\phi]=D\circ m_\phi-m_\phi\circ D$, the correspondence respects
commutators. Order at most $k$ is equivalently vanishing of
$[\cdots[[D,\phi_0],\phi_1],\ldots,\phi_k]$ for all functions $\phi_i$.
For $k=0$ this is $R^M$-linearity, and the Hadamard remainder gives the
induction. These are the source's global-section conditions, not a claim
for arbitrary nonsmooth, nonsoft or algebraic sheaves.

## Depends on

- [Bundle-theoretic differential operators](bundle-theoretic-operators.md)
- [Linear differential operators](linear-differential-operator.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §7.4, Definition 7.4.1, both softness conditions, and Propositions 7.4.2–7.4.6.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
