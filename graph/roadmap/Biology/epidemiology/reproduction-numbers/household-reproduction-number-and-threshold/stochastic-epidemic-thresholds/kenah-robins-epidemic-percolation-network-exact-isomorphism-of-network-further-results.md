# Above the threshold, random infectious periods lower the epidemic probability below that of bond percolation

Use the contact model of the page on the [size of the root out-component](root-out-component-size-generating-function.md), with contact degree $D$, $G(s)=\mathbb E[s^D]$, $Q=q(\tau)$ and $T=\mathbb E[Q]\in(0,1)$, and its branching model. Let $Z$ be the size of the out-component of the root, which is the size of the outbreak that starts there. Let $Z_0$ be the size of the cluster of the root if every edge is occupied independently with probability $T$. Then:

1. $Z$ and $Z_0$ have the same mean, and $\mathbb P(Z=\infty)>0$ if and only if $\mathbb P(Z_0=\infty)>0$.
2. $\mathbb E[z^Z;Z<\infty]\ge\mathbb E[z^{Z_0};Z_0<\infty]$ for all $z\in[0,1]$. In particular $\mathbb P(Z=\infty)\le\mathbb P(Z_0=\infty)$.
3. If $Q$ is not almost surely constant and $\mathbb P(Z_0=\infty)>0$, then $\mathbb P(Z=\infty)<\mathbb P(Z_0=\infty)$.
4. $\mathbb P(Z=1)=\mathbb E[G(1-Q)]\ge G(1-T)=\mathbb P(Z_0=1)$, with strict inequality if $Q$ is not almost surely constant and $\mathbb P(D\ge2)>0$. For $D=2$ the difference is the variance of $Q$.

The probability that the in-component of the root is infinite equals $\mathbb P(Z_0=\infty)$, by the page on the [root in-component](root-in-component-bond-pgf.md). So bond percolation with the mean contact probability $T$ gives the threshold, the mean outbreak size and the probability that the in-component is infinite correctly. Above the threshold, that is, if $\mathbb P(Z_0=\infty)>0$, it overestimates the probability of an infinite outbreak when the infectious periods make $Q$ random.

## Depends on

- [Size of the root out-component of an epidemic percolation network](root-out-component-size-generating-function.md)
- [The root in-component and bond cluster have the same size generating function](root-in-component-bond-pgf.md)
- [Outbreak size and epidemic probability under bond percolation on a configuration-model network](../../../epidemics-on-networks/stochastic-network-spatial-and-vector-models/bond-percolation-epidemics-on-configuration-networks/outbreak-size-and-epidemic-probability-under-bond-percolation.md), for the threshold, the mean and the epidemic probability of bond percolation

## Proof depends on

- [Size of the root out-component of an epidemic percolation network](root-out-component-size-generating-function.md): the generating function of $Z$ and the threshold
- [The root in-component and bond cluster have the same size generating function](root-in-component-bond-pgf.md): the generating function of $Z_0$
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Strict Jensen inequality for averages](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/strict-jensen-for-integrals.md)

## Expansion

Limit theorems for large finite contact networks need pages of their own: explicit sequences of random networks, the limit law of the sizes of small out-components, and the giant in-, out- and strongly connected components. The proof here uses Jensen's inequality for the generating functions.

## Remarks

The source's claims beyond the statement above. In the Abstract and in Section 2.2, pp. 4–5, Kenah and Robins describe, without a limit theorem, what the network says about large populations: a minor outbreak has the size of a finite out-component; epidemics become possible when a strongly connected component of positive density appears; a single initial case starts one if it can reach that component; and the attack rate is then the share of individuals that can be reached from the component (not read; unverified). No limit theorem is stated here.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 4, last paragraph, p. 11 (not read; unverified), for assertion 1.
- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 5, Lemma 5, Theorem 6 and the discussion after it, pp. 13–15 (not read; unverified), for assertions 2 and 3.
- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 1, pp. 1–2 (not read; unverified), for assertion 4 in the case $D=2$ with two possible infectious periods.
- The general form of assertion 4 and the proofs given with this page are derived here.
