# Tightness of amplification by subsampling

This page asks whether the privacy amplification bounds for Poisson subsampling and for sampling without replacement can be improved in general, by looking at a randomized membership mechanism that is run on a subsample of the data.

A mechanism $M$ takes a dataset and outputs a random value. For $\varepsilon \ge 0$ and $\delta \in [0,1]$, $M$ is $(\varepsilon,\delta)$-differentially private ($(\varepsilon,\delta)$-DP) if for every pair of neighbouring datasets $x, x'$ and every measurable set $E$ of outputs, $\Pr[M(x) \in E] \le e^{\varepsilon} \Pr[M(x') \in E] + \delta$. For probability measures $\mu, \mu'$ on the outputs and $\alpha \ge 1$, the hockey-stick divergence is $D_{\alpha}(\mu \| \mu') = \sup_E \big(\mu(E) - \alpha \mu'(E)\big)$. The privacy profile of $M$ is $\delta_M(\varepsilon) = \sup_{x, x'} D_{e^{\varepsilon}}(M(x) \| M(x'))$, the supremum taken over neighbouring $x, x'$; so $M$ is $(\varepsilon,\delta)$-DP exactly when $\delta_M(\varepsilon) \le \delta$.

Two subsampling schemes are each paired with a neighbouring relation, and $q \in (0,1]$ is the sampling rate. In Poisson subsampling, each record is kept independently with probability $q$, and neighbouring datasets differ by adding or removing a record. In sampling without replacement, a uniformly random subset of fixed size $qn$ (an integer at least $1$) is drawn from a dataset of size $n$, and neighbouring datasets of size $n$ differ by replacing a record. For both schemes, if $M$ is $(\varepsilon,\delta)$-DP then the subsampled mechanism is $(\varepsilon',\delta')$-DP with $\varepsilon' = \log(1 + q(e^{\varepsilon} - 1))$ and $\delta' = q\delta$, where $\log$ is the natural logarithm.

Records come from a universe containing at least two elements, and $v$ is one of them. For $p \in [0,1]$, randomized response $R_p$ takes a bit $b \in \{0,1\}$ and returns $b$ with probability $p$ and $1-b$ with probability $1-p$. The randomized membership mechanism $M_{v,p}$ takes a dataset $y$ and returns $R_p(\mathbb{1}[v \in y])$, where $\mathbb{1}[v \in y]$ is $1$ if $v$ is a record of $y$ and $0$ otherwise.

**Theorem.** Let $\varepsilon \ge 0$, $\delta \in [0,1]$, $q \in (0,1]$ and $p = (e^{\varepsilon} + \delta)/(e^{\varepsilon} + 1)$. Then $M_{v,p}$ is $(\varepsilon,\delta)$-DP, and for each of the two schemes above the mechanism $M'$ that runs $M_{v,p}$ on the subsample has privacy profile $\delta_{M'}(\varepsilon') = q\delta$ at $\varepsilon' = \log(1 + q(e^{\varepsilon} - 1))$. So this bound is tight: there are mechanisms for which no better $(\varepsilon',\delta')$ pair holds, in the sense that $M'$ is not $(\varepsilon', \delta'')$-DP for any $\delta'' < q\delta$.

## Proof sketch

Tightness uses randomized response on the subsampled record.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)
- [Privacy amplification by Poisson subsampling](privacy-amplification-by-poisson-subsampling.md)
- [Amplification by sampling without replacement](amplification-by-sampling-without-replacement.md)

## Proof depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- B. Balle, G. Barthe, M. Gaboardi, "Privacy Amplification by Subsampling: Tight Analyses via Couplings and Divergences", NeurIPS (2018), arXiv:1807.01647, Lemma lem:naturalS (Section on lower bounds).
