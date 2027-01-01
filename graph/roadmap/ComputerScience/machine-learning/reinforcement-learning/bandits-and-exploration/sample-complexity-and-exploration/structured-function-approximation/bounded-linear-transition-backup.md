# Bounded linear transition backup

Consider a linear MDP on a measurable state space $\mathcal S$ with horizon $H\ge 1$ and feature map $\phi:\mathcal S\times\mathcal A\to\mathbb R^d$, where $H$ and $d$ are positive integers. Fix $h\in\{1,\ldots,H\}$ and write its transition kernel as $P_h(B\mid x,a)=\langle\phi(x,a),\mu_h(B)\rangle$ for each measurable $B\subseteq\mathcal S$, where $\mu_h$ is a vector of $d$ finite signed measures. Assume $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal S\to[0,1]$, with integration coordinatewise and $\lVert\cdot\rVert_2$ the Euclidean norm. For every measurable $f:\mathcal S\to[0,H]$, the coefficient vector $b_h(f)=\int_{\mathcal S}f\,d\mu_h$ satisfies $\lVert b_h(f)\rVert_2\le H\sqrt d$ and represents the transition expectation at every state-action pair:

$$
\int_{\mathcal S}f(y)\,P_h(dy\mid x,a)=\langle\phi(x,a),b_h(f)\rangle.
$$

## Depends on

- [Linear MDP](linear-mdp.md)

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), arXiv:2006.10814v2, Definition 1 and footnote 2, p. 3, and Appendix A.4, proof of Proposition 6, p. 16.
- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125, arXiv:1907.05388v2, Appendix A, proof of Proposition 2.3, p. 15, and Appendix B, proof of Lemma B.1, p. 16.
