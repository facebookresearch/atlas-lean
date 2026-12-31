# Contacts beyond the root form a Galton–Watson process

Let $D$ be a random variable in $\mathbb N=\{0,1,\ldots\}$ with $0<\mu=\mathbb E[D]<\infty$, $G(s)=\mathbb E[s^D]$ and $G_1(s)=G'(s)/\mu$ for $0\le s\le1$, where $G'(1)=\mu$ is the derivative from the left, so that $G_1(1)=1$. Write $G_1'(1)\in[0,\infty]$ for the derivative of $G_1$ at $1$ from the left. Take the random tree in which the root has $D$ children and every other vertex has a number of children with the generating function $G_1$, all these numbers being independent. Let the periods $\tau_v\ge0$ of the vertices and the rates $\Lambda_{vw}\ge0$ of the ordered neighboring pairs be independent and identically distributed, each family with its own law, and independent of each other and of the tree. Given all this, the contact from a vertex $v$ to a child $w$ takes place with probability $1-e^{-\Lambda_{vw}\tau_v}$, independently for all pairs. Put $q(t)=\mathbb E[1-e^{-\Lambda t}]$, $Q=q(\tau)$ and $T=\mathbb E[Q]$.

Call a vertex reached if all steps from the root to it along the tree are contacts in this direction.

1. The number of children that the root contacts has the generating function $\mathbb E[G(1-Q+Qs)]$ and the mean $\mu T$.
2. Given the number of children that the root contacts, the reached vertices behind the different contacted children, with these children, form independent Galton–Watson processes. The offspring law has the generating function $f(s)=\mathbb E[G_1(1-Q+Qs)]$ and the mean $T\,G_1'(1)\in[0,\infty]$, with $0\cdot\infty=0$: if $T=0$, the mean is $0$.

The contact by which a vertex is reached depends on the period of its parent and on the rate of that pair. So it does not change the law of the period of the vertex itself, and the vertex contacts its own children with a fresh value of $Q$. The contacts of one vertex to its different children are in general not independent, as they share its period.

## Depends on

- [The root in-component and bond cluster have the same size generating function](root-in-component-bond-pgf.md), for the contact model

## Proof depends on

None.

## Expansion

Compare the generating functions with those of the outgoing edges in the cited paper.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 3.2.1, (9a)–(10) (not read; unverified): background, for the generating functions of out-components.
- The statement in this form and its proof are derived here.
