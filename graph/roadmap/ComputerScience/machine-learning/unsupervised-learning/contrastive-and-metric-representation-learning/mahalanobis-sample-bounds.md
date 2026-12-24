# Sample bounds for Mahalanobis learning under distance and classifier losses

How many independent observations suffice to learn a Mahalanobis weighting, and when can a Frobenius bound replace the ambient dimension? The two criteria use different data: distance loss compares pairs, while classifier loss evaluates each transformed observation separately.

## Expansion

- Separate the one-sided distance bounds in Theorem 1 and Lemma 5 from a bound for the centred loss $\phi^\lambda(r,a)-\phi^\lambda(0,a)$, accounting for label-dependent offsets and the confidence range.
- Resolve the dimension range and whether observations or pairs are counted in the threshold-loss lower bound of Theorem 2.
- Check the cover radius and logarithmic factors in the classifier margin bound of Theorem 3, including the interpretation of $1/(2\lambda B)$ when $\lambda B=0$.
- Resolve the shift and threshold assumptions and the direction of the risk comparison in the classifier lower bound of Theorem 4, stating separately the raw class closed under shifts, its clipped version and the $[0,1]$-valued class on which the margin error acts.
- Determine which loss bounds are needed for the network estimate in Lemma 6.
- Separate the simultaneous deviation in Theorem 7 from its penalized excess-risk claim, accounting for the penalty scale and zero prior masses, on one domain common to both risks and the classes $\mathcal M^d$.
- Record the remaining proof prerequisites as pages from settled sources: the cover of the transformed class in the sup-norm on the sample (Appendix A.3), which differs from the [empirical covering number](../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md) in the Euclidean norm; the simplex construction and binary testing bound (Theorem 2); covers and packings for the transformed class (Theorems 3 and 4); the comparison of Gaussian and Rademacher complexities (Lemma 6); and the weighted union bound (Theorem 7).

## Remarks

The source's claims beyond the statement above. The rates below are those reported in the proceedings, not assertions that the stated hypotheses suffice.
Write $P$ for a law on $\mathbb R^D\times\{0,1\}$, $D\ge1$, and $M^*$ for a population minimizer over the unit spectral norm class $\mathcal M$ for the risk in question. In the upper bounds $\|X\|_2\le B$ almost surely, $m\ge1$, $0<\delta<1$ and the claimed probability is at least $1-\delta$.

**Distance loss.** For a loss $\phi^\lambda$ that is $\lambda$-Lipschitz in squared distance, Theorem 1 (p. 3) and Lemma 5 (p. 5) report, on $m$ independent pairs from $2m$ draws,

$$
\sup_{M\in\mathcal A}\big(R_\phi(M)-\widehat R_\phi(M)\big)
\le O\!\left(\lambda B^2\sqrt{\frac{s\ln(1/\delta)}m}\right).
$$

Theorem 1 uses $\mathcal A=\mathcal M$ and $s=D$. Lemma 5 takes a class of weightings $\mathcal A$ and $s=d(\mathcal A)=\sup_{M\in\mathcal A}\|M^\top M\|_F^2$.

For each empirical risk minimization rule $A$ for the clipped threshold loss, Theorem 2 (p. 4) claims there are $\lambda\ge0$ and $0\le U<L$ independent of $D$ such that for every $0<\epsilon,\delta<1/64$ there is a bounded-support law $P$ for which

$$
m\le\frac{D+1}{512\epsilon^2}\quad\Longrightarrow\quad
\Pr\{R_\phi(A(S_m))-R_\phi(M^*)>\epsilon\}>\delta.
$$

Here $\phi=\phi^\lambda_{L,U}$. Theorem 2 describes $S_m$ as $m$ independent draws from $P$ without specifying the pairing in that statement.

**Classifier loss.** Write $F_t$ for the fat-shattering dimension of $\mathcal H$ at scale $t>0$. For scores in $[0,1]$, Attias and Hanneke (p. 4) use the following test. Give each point of a finite set a threshold in $[0,1]$. For every assignment of signs there must be an $h\in\mathcal H$ scoring at least $t$ above each positive point's threshold and at least $t$ below each negative point's threshold. The dimension is the supremum of set sizes admitting such thresholds.
For $\lambda$-Lipschitz hypotheses, $0<\gamma\le1/2$ and $1\le F_{\gamma/16}\le m$, Theorem 3 (p. 4) reports the following bound on $m$ unpaired observations, with $u=\min\{\gamma/2,1/(2\lambda B)\}$:

$$
\sup_{M\in\mathcal M}\big(R_{\mathcal H}(M)-\widehat R^\gamma_{\mathcal H}(M)\big)
\le O\!\left(\sqrt{\frac{\ln(1/\delta)+D^2\ln(D/u)+F_{\gamma/16}\ln(m/\gamma)}{m}}\right).
$$

Theorem 4 (p. 4) takes $0<\gamma<1/8$ and a base class of real-valued $\lambda$-Lipschitz functions closed under adding every real constant, each of which takes values in $[1/2-4\gamma,1/2+4\gamma]$ after a threshold the statement does not specify. The statement does not say whether its classifier error and margin error act on this raw class, on its clipped version or on a class with values in $[0,1]$ as on the classifier error page; this is left unresolved here. For every learning rule $A$ and $B\ge1$, Theorem 4 then quantifies $\lambda\ge0$ existentially and claims that for each $0<\epsilon,\delta<1/64$ some $B$-bounded law gives

$$
m\ln^2 m<O\!\left(\frac{D^2+F_{768\gamma}}{\epsilon^2\ln(1/\gamma^2)}\right)
\quad\Longrightarrow\quad
\Pr\{R_{\mathcal H}(M^*)>R^\gamma_{\mathcal H}(A(S_m))+\epsilon\}>\delta.
$$

For two-layer networks with activation Lipschitz constant $\gamma>0$ and loss Lipschitz constant $\lambda$, Lemma 6 (p. 6) reports on $m$ unpaired observations

$$
\sup_{M\in\mathcal A}\big(R_{\sigma,\phi}(M)-\widehat R_{\sigma,\phi}(M)\big)
\le O\!\left(B\lambda\gamma\sqrt{\frac{d(\mathcal A)\ln(D/\delta)}{m}}\right).
$$

**Adaptation.** For masses $\mu_d\ge0$ summing to one over $d=1,2,\ldots$, Theorem 7 (p. 6, equation (3)) reports simultaneously for all $d$ and $M\in\mathcal M^d$

$$
R(M)-\widehat R(M)\le O\!\left(CB\lambda\sqrt{\frac{d\ln(1/(\delta\mu_d))}{m}}\right).
$$

The display ranges over $\mathcal M^d$, which contains $0$ and matrices whose largest singular value differs from $1$, while both risks are defined on $\mathcal M$; the printed domain is ambiguous, and no reading of it is asserted here.
Here $\lambda\ge0$ and $C=B$ for distance risk or $C=\gamma\sqrt{\ln D}$ for two-layer network risk, with $R,\widehat R$ the respective population and empirical risks. Theorem 7 denotes the independent sample by $S_m$ in both cases. It does not specify a value for the logarithm at $\mu_d=0$.
For metric learning complexity at most $d$ and $\epsilon>0$, the same theorem claims $R(\widehat M)-R(M^*)\le O(\epsilon)$ when

$$
m\ge\Omega\!\left(d(CB\lambda)^2\ln(1/(\delta\mu_d))/\epsilon^2\right),
$$

where $\widehat M$ minimizes the following criterion over $\mathcal M$:

$$
\widehat R(M)+CB\lambda\,d_M\sqrt{\frac{\ln(1/(\delta\mu_{d_M}))}{m}},
\qquad d_M=\lceil\|M^\top M\|_F^2\rceil.
$$

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Frobenius complexity of Mahalanobis weightings](mahalanobis-frobenius-complexity.md)
- [Distance-based risk for Mahalanobis learning](mahalanobis-distance-risk.md)
- [Clipped threshold loss for Mahalanobis learning](mahalanobis-clipped-threshold-loss.md)
- [Classifier error and margin error after a Mahalanobis weighting](mahalanobis-classifier-risk.md)
- [Two-layer network risk after a Mahalanobis weighting](mahalanobis-two-layer-risk.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [ERM learner](../../pac-learning/empirical-risk-minimization/is-ermlearner.md)

## Proof depends on

- [Population Rademacher](../../generalization-bounds-and-concentration/rademacher-complexity/population-rademacher.md): complexity of the squared distances before applying the loss.
- [The contraction lemma](../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity-coord-map-le.md): passing to Lipschitz losses.
- [Population Rademacher generalization bound](../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-generalization-population-hig.md): the generalization step for bounded costs.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §3, Theorems 1–4, pp. 3–4, and §4, Lemmas 5–6 and Theorem 7, pp. 5–6 (claims as printed).
- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*, author copy with appendices](https://www.cs.columbia.edu/~verma/papers/mlearn_nips15.pdf), 2015, Appendix A.1–A.2, pp. 10–16 (distance), A.3–A.4, pp. 16–20 (margin), A.5–A.7, pp. 21–22 (refinements and adaptation). These are references for proof prerequisites only, not a separate settling source.
- I. Attias and S. Hanneke, [*Adversarially Robust PAC Learnability of Real-Valued Functions*](https://proceedings.mlr.press/v202/attias23a/attias23a.pdf), ICML 2023, §2, p. 4, Complexity measures (fat-shattering definition only).
