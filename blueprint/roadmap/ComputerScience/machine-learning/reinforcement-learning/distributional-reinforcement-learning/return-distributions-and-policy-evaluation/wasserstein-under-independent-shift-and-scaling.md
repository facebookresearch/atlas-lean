# Wasserstein distance under an independent shift and a scaling

Let $p \ge 1$ and $\gamma$ be real numbers and $\rho, \nu, \mu$ Borel probability measures on $\mathbb{R}$. Write
$S_\gamma(t) = \gamma t$, $(S_\gamma)_\# \nu$ for the
[law](../../../../../Probability/foundations/probability-measures/probability-measure-map.md) of $\gamma U$ when
$U \sim \nu$, $*$ for the
[convolution](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md) of probability
measures and $W_p$ for the
[Wasserstein distance](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
of order $p$, which takes values in $[0, \infty]$. Then
$W_p(\rho * (S_\gamma)_\# \nu, \rho * (S_\gamma)_\# \mu) \le |\gamma| \, W_p(\nu, \mu)$; and, for every probability
space $(\Omega, P)$ and almost everywhere measurable $R, U, V : \Omega \to \mathbb{R}$ with laws $\rho$, $\nu$ and $\mu$
such that $R$ is independent of $U$ and $R$ is independent of $V$,
$W_p(\mathrm{Law}(R + \gamma U), \mathrm{Law}(R + \gamma V)) \le |\gamma| \, W_p(\nu, \mu)$.

## Remarks

- *The sources.* Bellemare, Dabney and Munos take "$\gamma \in [0, 1]$ is the discount factor" (Section 2, p. 2) and
  state: "Consider a scalar $a$ and a random variable $A$ independent of $U, V$. The metric $d_p$ has the following
  properties: $d_p(aU, aV) \le |a| d_p(U, V)$ (P1) $d_p(A + U, A + V) \le d_p(U, V)$ (P2)" (Section 3.2, p. 3). With
  "Let $\mathcal{Z}$ denote the space of value distributions with bounded moments." (p. 3), their proof of Lemma 3
  continues: "$d_p(\mathcal{T}^\pi Z_1(x, a), \mathcal{T}^\pi Z_2(x, a)) = d_p(R(x, a) + \gamma P^\pi Z_1(x, a),
  R(x, a) + \gamma P^\pi Z_2(x, a)) \le \gamma d_p(P^\pi Z_1(x, a), P^\pi Z_2(x, a))$" (Appendix B, p. 12).
- *A second source.* Gerstenberg, Neininger and Spiegel state: "The random pairs $(R_1, J_1), \dots, (R_d, J_d)$
  together with some constant $\gamma \in (0, 1)$ define (a version of) the distributional Bellman operator as
  follows: [...] $\mathcal{T}_i(\eta) = \mathcal{T}_i(\eta_1, \dots, \eta_d) = \mathcal{L}(R_i + \gamma G_{J_i})$,
  (1.5) where on the right hand side $\mathcal{L}(G_j) = \eta_j$ for each $j \in [d]$ and
  $G_1, \dots, G_d, (R_i, J_i)$ are independent." (Section 1.2, p. 5), and, in Remark 3, for "$p \ge 1$" and
  "$d'_p(\eta, \nu) = \max_{i \in [d]} d_p(\eta_i, \nu_i)$": "if for all $j \in [d]$ it holds that
  $\mathbb{E}[|R_j|^p] < \infty$, that is $\mathcal{L}(R_j) \in \mathscr{P}_p(\mathbb{R})$, then the restriction
  $\mathcal{T}_{|\mathscr{P}_p(\mathbb{R})^d}$ of $\mathcal{T}$ to $\mathscr{P}_p(\mathbb{R})^d$ maps to
  $\mathscr{P}_p(\mathbb{R})^d$ and is a $\gamma$-contraction with respect to $d'_p$." (p. 8). Their operator with
  $d = 1$ and $J_1 = 1$ is $\eta \mapsto \mathcal{L}(R_1) * (S_\gamma)_\# \eta$.
- *How the page extends the sources.* The statement takes all Borel probability measures on $\mathbb{R}$, with no
  moment assumption, and every real $\gamma$, with the factor $|\gamma|$. Bellemare, Dabney and Munos take
  $\gamma \in [0, 1]$ and value distributions with bounded moments; Gerstenberg, Neininger and Spiegel take
  $\gamma \in (0, 1)$ and laws with finite $p$-th moments.
- *Conventions.* The product $|\gamma| \, W_p(\nu, \mu)$ is that of $[0, \infty]$, where $0 \cdot \infty = 0$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the
  34th International Conference on Machine Learning (ICML 2017); page numbers from arXiv:1707.06887v1,
  <https://arxiv.org/abs/1707.06887v1>: Section 2 (p. 2), Section 3.2, properties (P1) and (P2) (p. 3), and
  Appendix B, proof of Lemma 3 (p. 12).
- J. Gerstenberg, R. Neininger and D. Spiegel, *On solutions of the distributional Bellman equation*, Electronic
  Research Archive 31(8) (2023) 4459–4483, <https://doi.org/10.3934/era.2023228>; page numbers from
  arXiv:2202.00081v3: Section 1.2, eq. (1.5) (p. 5), and Remark 3 (p. 8).
