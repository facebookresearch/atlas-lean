# Leaf-tensor parametrization of the general Markov model

Let $T$ be a finite tree with at least two distinctly labeled leaves and with every internal vertex of degree at least three. Let $L$ be its set of leaves, let $r$ be any vertex, and direct each edge away from $r$. Write $s(e)$ and $t(e)$ for the initial and terminal vertices of a directed edge $e$. For a positive integer $\kappa$, put $[\kappa]=\{1,\ldots,\kappa\}$. Take a complex vector $\pi$ indexed by $[\kappa]$ whose entries sum to one and, for each edge $e$, a complex $\kappa\times\kappa$ matrix $M_e$ whose rows each sum to one. The normalized leaf-tensor parametrization $\phi_r$ sends these parameters to the tensor $P$ indexed by leaf assignments $i:L\to[\kappa]$, with entries

$$
P(i)=\sum_{\substack{b:V(T)\to[\kappa]\\ b|_L=i}}\pi_{b(r)}\prod_{e\in E(T)}M_e\bigl(b(s(e)),b(t(e))\bigr).
$$

Here $V(T)$ and $E(T)$ are the vertex and edge sets. Restricting all parameter entries to nonnegative real numbers gives the probabilistic general Markov model, in which $P(i)$ is the probability of the leaf assignment $i$.

## Depends on

- [Is Away From](general-markov-flattening/is-away-from.md)
- [Is Stochastic](general-markov-flattening/is-stochastic.md)
- [Is Complex Stochastic](general-markov-flattening/is-complex-stochastic.md)

## Proof depends on

None.

## Sources

- E. S. Allman and J. A. Rhodes, Phylogenetic ideals and varieties for the general Markov model, Advances in Applied Mathematics 40 (2008), 127–148, doi:10.1016/j.aam.2006.10.002; arXiv:math/0410604v2, Section 2, equation (1) and the complex extension following Lemma 1.
