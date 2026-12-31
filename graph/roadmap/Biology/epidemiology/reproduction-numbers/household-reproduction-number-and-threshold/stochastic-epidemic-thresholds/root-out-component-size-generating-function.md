# Size of the root out-component of an epidemic percolation network

Take a rooted contact graph with root contact degree $D$, its generating function $G(s)=\mathbb E[s^D]$ and $0<\mu=\mathbb E[D]<\infty$, independent and identically distributed periods $\tau_v\ge0$ of the vertices and rates $\Lambda_{vw}\ge0$ of the ordered pairs, and contacts as on the page on the [root in-component](root-in-component-bond-pgf.md): given everything else, the contact from $v$ to a neighbor $w$ takes place with probability $1-e^{-\Lambda_{vw}\tau_v}$, independently for all ordered neighboring pairs. Put $q(t)=\mathbb E[1-e^{-\Lambda t}]$, $Q=q(\tau)$ and $T=\mathbb E[Q]$, and assume $0<T<1$. Let $G_1(s)=G'(s)/\mu$ and $m=G_1'(1)\in[0,\infty]$, with derivatives at $1$ from the left.

In the branching model with independent descendant branches, let $Z$ be the number of vertices that can be reached from the root by contacts in their given direction, the root included, never going back along the edge of arrival. For $z\in[0,1]$ let $E(z)$ be the least solution in $[0,1]$ of

$$
E=z\,\mathbb E\bigl[G_1(1-Q+QE)\bigr].
$$

Then $\mathbb E[z^Z;Z<\infty]=z\,\mathbb E\bigl[G(1-Q+QE(z))\bigr]$ for all $z\in[0,1]$. Moreover

$$
\mathbb E[Z]=1+\frac{\mu T}{1-Tm}\ \text{ if }Tm<1,\qquad
\mathbb P(Z=\infty)>0\iff Tm>1 .
$$

## Depends on

- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)
- [The root in-component and bond cluster have the same size generating function](root-in-component-bond-pgf.md), for the contact model and the branching model

## Proof depends on

- [Contacts beyond the root form a Galton–Watson process](contacts-beyond-the-root-form-a-branching-process.md)
- [The generating function of the total progeny is a least solution](../../../../../Probability/branching-processes/total-progeny-and-the-hitting-time-theorem/generating-function-of-the-total-progeny.md), for $E(z)$
- [Mean total progeny equals $1/(1-m)$](../../../../../Probability/branching-processes/total-progeny-and-the-hitting-time-theorem/mean-total-progeny-eq.md), for the mean of $Z$
- [Extinction probability is the least fixed point](../../../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob.md)
- [Galton–Watson extinction criterion](../../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

The steps of the proof have pages, listed above: the contacts beyond the root as a Galton–Watson process, in which a vertex reached by a contact has its own period, and the generating function of the total progeny. It remains to compare the equations with those for out-components in the cited paper.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 3.2.1, (9a)–(10), and Section 5, Lemma 4, p. 13 (not read; unverified), for the generating function of the size of the root out-component.
- The formula for the mean, the form of the threshold and the proof are derived here.
