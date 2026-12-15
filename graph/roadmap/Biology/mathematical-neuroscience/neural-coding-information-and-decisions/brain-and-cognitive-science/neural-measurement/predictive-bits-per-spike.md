# Predictive log likelihood per spike

A spike-time model can assign the right mean count yet put its rate peaks at the wrong times. A likelihood ratio on a held-out recording compares the probabilities assigned to the same data, including the intervals with no spikes.

On $[0,T]$, with $T>0$, observe an ordered simple spike train $0<t_1<\cdots<t_n\leq T$, $n>0$. Fix the stimulus and initial history. Suppose a nonexplosive point-process model has a positive predictable conditional intensity $\lambda(t\mid H_{t^-})$ with finite integral along the observed history. Compare it with a homogeneous Poisson baseline of rate $r_0>0$. The log density ratio in bits per observed spike is

$$
G=\frac{1}{n\log 2}\left[\sum_{j=1}^n\log\frac{\lambda(t_j\mid H_{t_j^-})}{r_0}
-\int_0^T\big(\lambda(t\mid H_{t^-})-r_0\big)\,dt\right].
$$

**Derivation.** The ordered-event density is the product of the intensities just before the spikes times the survival factor $\exp(-\int_0^T\lambda\,dt)$. Divide by $r_0^n e^{-r_0T}$ before taking the logarithm. For a predictive comparison fix fitted parameters, including any estimated baseline rate, without using test responses. A count-matched descriptive comparison instead uses $r_0=n/T$; say which baseline is used.

**Example.** Take two successive one-second bins and one spike inside each. A model predicting $1$ spike/s in both earns zero gain against a $1$ spike/s baseline. A model predicting $1.5$ then $0.5$ spikes/s has the same integrated rate but earns $\tfrac12\log_2(0.75)<0$ bits/spike. This score on one train is not a mutual information estimate by itself. With zero observed spikes the log density ratio still exists, but the per-spike score does not.

## Depends on

None.

## Proof depends on

- [Time-rescaling theorem for marked point processes](../../../stochastic-neurons-and-spike-train-statistics/marked-point-process-time-rescaling/time-rescaling-theorem-for-marked-point-processes.md) (the density in the expansion, with one mark).

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§9.2, likelihood of a spike train](https://neuronaldynamics.epfl.ch/online/Ch9.S2.html) and [§10.3, especially §10.3.2, Eqs. (10.40)–(10.41)](https://neuronaldynamics.epfl.ch/online/Ch10.S3.html), held-out evaluation and the count-matched baseline.
