# The set of nodes without one-period no-arbitrage is polar

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options, $e = 0$), for $t \in \{0, \dots, T-1\}$ and $\omega \in \Omega_t$ write $\mathrm{NA}(\mathcal P_t(\omega))$ for the no-arbitrage condition of the one-period market with price increment $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ on $\Omega_1$ under $\mathcal P_t(\omega)$, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). For $t \in \{0, \dots, T-1\}$ the set

$$N_t = \{\omega \in \Omega_t : \mathrm{NA}(\mathcal P_t(\omega)) \text{ fails}\}$$

is [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md), and if $\mathrm{NA}(\mathcal P)$ holds, then $N_t$ is $\mathcal P$-polar.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Measurability of the quasi-sure support and of its polar cone](../quasi-sure-supports-and-measurable-martingale-measures/measurability-of-the-quasi-sure-support.md)
- [Jankov–von Neumann selection theorem](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/jankov-von-neumann-selection.md)
- [Borel modifications of universally measurable functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-modifications-of-universally-measurable-functions.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)
- [One-period no-arbitrage and polar-cone symmetry](one-period-no-arbitrage-and-polar-cone-symmetry.md)
- [Castaing representation of the one-period polar cone](castaing-representation-of-the-one-period-polar-cone.md)
- [A Borel graph version of the one-period polar cone](borel-graph-version-of-the-one-period-polar-cone.md)

## Expansion


The polar-cone symmetry criterion identifies the histories at which one-period no-arbitrage fails. The Castaing representation and its Borel graph version supply the cone used to select an arbitrage direction and a local model under a fixed history law. The remaining prerequisite is the measurability of the event that the cone equals its reflection, for which the proof of Lemma 4.6 (p. 842) invokes Rockafellar (1976), Proposition 1A.

- Prove that, with $X^\omega = S_{t+1}(\omega, \cdot) - S_t(\omega)$, $\Lambda(\omega) = \operatorname{supp}_{\mathcal P_t(\omega)}(X^\omega)$ and $\Lambda^\circ(\omega)$ its polar cone, $\mathrm{NA}(\mathcal P_t(\omega))$ holds if and only if $\Lambda^\circ(\omega) = -\Lambda^\circ(\omega)$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 21).
- Prove that $\{\omega : \Lambda^\circ(\omega) = -\Lambda^\circ(\omega)\}$ is universally measurable (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 21, citing R. T. Rockafellar, 1976, Proposition 1A).
- Prove that a universally measurable map into $\mathbb R^d$ with nonempty closed values has a universally measurable Castaing representation (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 21, citing C. D. Aliprantis and K. C. Border, 2006, Corollary 18.14, p. 601).
- Prove that a Borel map into $\mathbb R^d$ with nonempty closed values has a Borel graph (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 21, citing C. D. Aliprantis and K. C. Border, 2006, Theorem 18.6, p. 596).
- Prove that for $P_* \in \mathcal P$ there is a Borel map $\Lambda^\circ_*$ with nonempty closed values and $\Lambda^\circ_* = \Lambda^\circ$ $P_*$-almost surely (stated without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 21).
- For the selection step, use the Borel test $\psi(\omega,P,y)=P\{y\cdot X^\omega>0\}$. On the true polar cone and for admissible $P$, positivity of this test is equivalent to positivity of the expected gain, allowing infinite expectation. This formulation avoids requiring integrability away from the cone (compare Bouchard and Nutz, proof of Lemma 4.6, p. 21) (not read; unverified).
- Prove that $\Phi(\omega) = \{(y, P) \in \Lambda^\circ_*(\omega) \times \mathcal P_t(\omega) : \psi(\omega,P,y)>0\}$ has analytic graph (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, pp. 21–22).
- Select a universally measurable pair from $\Phi$ on its nonempty fibres. Extend the kernel by a universally measurable choice from $\mathcal P_t(\omega)$ on empty fibres. Set the position to zero on empty fibres and wherever the selected position lies outside the true cone $\Lambda^\circ(\omega)$. Denote the resulting position and kernel by $y(\omega)$ and $P(\omega)$ (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 22, citing D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, 1978, Proposition 7.49, p. 182).
- Prove that $N_t = \{\Phi \ne \emptyset\}$ $P_*$-almost surely and that the modified pair still belongs to $\Phi$ at $P_*$-almost every history in $N_t$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 22).
- Prove that the strategy $H$ using the corrected position, with $H_{t+1} = y$ and $H_s = 0$ for $s \ne t+1$, satisfies $H \bullet S_T \ge 0$ $\mathcal P$-quasi surely (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 22).
- At every later time $s$, choose a universally measurable transition $\tilde P_s(\omega)\in\mathcal P_s(\omega)$ at every history. Prove that $P^* = P_*|_{\Omega_t} \otimes P \otimes \tilde P_{t+1} \otimes \cdots \otimes \tilde P_{T-1}$ lies in $\mathcal P$ and $P^*\{H \bullet S_T > 0\} > 0$ when $P_*(N_t) > 0$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.6, p. 22).

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, Lemma 4.6 and its proof (PDF pp. 21–22).
- arXiv:1305.6008v3 (2015), read; published as B. Bouchard and M. Nutz, *The Annals of Applied Probability* 25(2):823–859, 2015. The step locators follow this version.
