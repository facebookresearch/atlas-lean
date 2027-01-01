# Pollard's uniform-entropy Donsker theorem

A nonempty pointwise measurable class of measurable functions with square-integrable envelope whose uniform entropy integral is finite is a Donsker class for every law under which the envelope is square integrable.

Let $F$ be a nonempty class of measurable functions on $(Z, \mathcal{A})$ that is pointwise measurable (there is a countable $G \subseteq F$ such that every $f \in F$ is the pointwise limit of a sequence in $G$), with a measurable envelope $F_{\mathrm{env}} \ge \sup_{f \in F}|f|$, and define

$$
J(1) = \int_{0}^{1}\sup_{Q}\sqrt{\log N\big(\varepsilon\|F_{\mathrm{env}}\|_{Q,2}, F, L_2(Q)\big)}\,d\varepsilon,
$$

the supremum over finitely discrete probability measures $Q$ with $\|F_{\mathrm{env}}\|_{Q,2} > 0$.

**Theorem (Pollard).** If $J(1) < \infty$, then $F$ is $P$-Donsker for every probability measure $P$ with $\mathbb{E}_PF_{\mathrm{env}}^2 < \infty$: the empirical process $\sqrt n(P_n - P)f$, $f \in F$, converges weakly in $\ell^\infty(F)$, in the Hoffmann-Jorgensen sense of outer expectations, to a tight centered Gaussian process with covariance $P(fg) - P(f)P(g)$. If $F_{\mathrm{env}} = 0$ $P$-almost surely, both processes are zero.

## Expansion

After symmetrization, conditionally on the sample the Rademacher process is sub-Gaussian for the empirical $L_2(P_n)$ metric, so a chaining bound controls its modulus of continuity by the entropy integral evaluated with $Q = P_n$. The uniform entropy condition bounds the normalized integral independently of the sample; the bound on the process carries in addition the empirical envelope norm $\|F_{\mathrm{env}}\|_{P_n,2}$. Integrability of the envelope converts this into asymptotic equicontinuity in $L_2(P)$. A good expansion adds pages for envelopes and uniform entropy, the conditional sub-Gaussian chaining bound, and asymptotic equicontinuity.

## Depends on

- [Dudley's central limit theorem for empirical measures on VC classes](vc-classes-are-universal-donsker.md)
- [Empirical Covering Number](../../rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Dudley's central limit theorem for empirical measures on VC classes](vc-classes-are-universal-donsker.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)

## Sources

- David Pollard, *A central limit theorem for empirical processes*, Journal of the Australian Mathematical Society (Series A) 33(2) (1982), main central limit theorem under the uniform entropy condition. <https://doi.org/10.1017/s1446788700018371>
- Aad W. van der Vaart, Jon A. Wellner, *Weak Convergence and Empirical Processes*, Springer Series in Statistics (1996), Section 2.5.1 (uniform entropy Donsker theorem). <https://doi.org/10.1007/978-1-4757-2545-2>
