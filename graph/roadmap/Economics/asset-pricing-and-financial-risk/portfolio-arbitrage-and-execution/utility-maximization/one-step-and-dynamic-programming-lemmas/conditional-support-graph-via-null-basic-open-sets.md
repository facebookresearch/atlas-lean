# Conditional-support graph via null basic open sets

**Lemma (Rásonyi and Stettner, proof of Proposition A.1).** Let $(\Omega,\mathcal F,P)$ be a probability space, let $\mathcal H\subseteq\mathcal F$ be a sub-$\sigma$-algebra containing the $P$-null sets, and let $\mu(\cdot,\omega)$ be a regular conditional distribution of an $\mathbb R^d$-valued random variable given $\mathcal H$. Write $S(\omega)$ for the support of $\mu(\cdot,\omega)$. For any countable base $\mathcal G$ of the topology of $\mathbb R^d$,

$$\{(\omega,x):x\notin S(\omega)\}=\bigcup_{G\in\mathcal G}\bigl(\{\omega:\mu(G,\omega)=0\}\times G\bigr).$$

Each rectangle is measurable in $\mathcal H\otimes\mathcal B(\mathbb R^d)$, where $\mathcal B(\mathbb R^d)$ is the Borel $\sigma$-algebra. Thus $S$ has closed values and a measurable graph.

## Depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- M. Rásonyi and Ł. Stettner, “On utility maximization in discrete-time financial market models,” *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, IMS electronic reprint arXiv:math/0505243v1, Appendix, p. 28, opening countable-base argument in the proof of Proposition A.1.
