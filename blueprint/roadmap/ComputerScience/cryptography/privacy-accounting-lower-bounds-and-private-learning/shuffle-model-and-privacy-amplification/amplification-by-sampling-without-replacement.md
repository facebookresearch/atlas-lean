# Amplification by sampling without replacement

This page is about running a differentially private mechanism on a uniformly random subset of fixed size, drawn without replacement from a dataset. It asks how the privacy parameters of the subsampled mechanism compare with those of the original mechanism when neighbouring datasets differ by replacing one record.

A mechanism $M$ takes a dataset and outputs a random value. Two datasets of the same size are neighbouring when one is obtained from the other by replacing a single record with a different record. For $\varepsilon \ge 0$ and $\delta \in [0,1]$, $M$ is $(\varepsilon,\delta)$-differentially private ($(\varepsilon,\delta)$-DP) if for every pair of neighbouring datasets $x, x'$ and every measurable set $E$ of outputs, $\Pr[M(x) \in E] \le e^{\varepsilon} \Pr[M(x') \in E] + \delta$. Let $n \ge 1$ be the dataset size and let $q \in [0,1]$ be such that $qn$ is an integer. Sampling without replacement maps a dataset $x$ of size $n$ to a subset of $x$ of size $qn$, chosen uniformly at random among all such subsets. The subsampled mechanism feeds this subset to $M$, which is defined on datasets of size $qn$. Write $\varepsilon' = \log(1 + q(e^{\varepsilon} - 1))$, where $\log$ is the natural logarithm.

**Theorem.** Let $M$ be $(\varepsilon,\delta)$-differentially private on datasets of size $qn$. If $M$ is run on a uniformly random subset of fixed size $qn$ (sampling without replacement, neighbouring datasets differing by replacing a record), then the resulting mechanism on datasets of size $n$ is

$$
\big(\log(1 + q(e^{\varepsilon} - 1)),\; q\delta\big)\text{-DP}.
$$

For small $\varepsilon$ this gives $\varepsilon' \approx q\varepsilon$.

## Proof sketch

Express the subsampled output distribution on each of two neighbouring datasets as a mixture over subsamples, and couple the subsamples so that they coincide except, with probability $q$, in the differing record. Advanced joint convexity of the hockey-stick divergence $D_{\alpha}(\mu \| \mu') = \sup_E \big(\mu(E) - \alpha \mu'(E)\big)$, $D_{e^{\varepsilon'}}\big((1-q)\mu + q\nu \,\|\, (1-q)\mu + q\nu'\big) = q D_{e^{\varepsilon}}(\nu \| (1-\beta)\mu + \beta\nu')$ with $e^{\varepsilon'} = 1 + q(e^{\varepsilon}-1)$ and $\beta = e^{\varepsilon'}/e^{\varepsilon}$, then reduces to the privacy of $M$ on the coupled pair. Here $\mu$ is the output distribution of $M$ on the part where the coupled subsamples coincide, and $\nu$, $\nu'$ are the output distributions on the parts where they differ.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- B. Balle, G. Barthe, M. Gaboardi, "Privacy Amplification by Subsampling: Tight Analyses via Couplings and Divergences", NeurIPS (2018), arXiv:1807.01647, Theorem thm:wo (Section "Privacy Amplification Bounds", Sampling Without Replacement; Table tab:results).
