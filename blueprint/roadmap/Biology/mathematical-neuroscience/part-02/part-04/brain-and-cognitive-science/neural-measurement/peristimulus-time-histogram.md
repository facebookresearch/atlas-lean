# Peristimulus time histogram

A peristimulus time histogram (PSTH) estimates how a single neuron's firing rate changes after a repeatable event. The average is over aligned trials, not over neurons or over the whole recording.

Record the same neuron for $K\geq 1$ complete repetitions of one stimulus. Align each trial at the same stimulus event, and use the same half-open time bin $B=[t,t+\Delta)$, of width $\Delta>0$ seconds. If $n_k(B)$ is the number of spikes in trial $k$ in this bin, the PSTH height in spikes per second is

$$
\widehat r(B)=\frac{1}{K\Delta}\sum_{k=1}^K n_k(B).
$$

For a partition of the observation window, the sum of the bar areas is the mean number of spikes per trial. A bar is a rate, not the probability of at least one spike: a trial may contribute several spikes to one bin.

**Example.** Four trials contribute $0,1,2,1$ spikes in the same 50 ms bin. The height is $20$ spikes/s; its area is one spike per trial. The fraction of trials with at least one spike is instead $3/4$. No Poisson assumption enters any of these calculations.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§7.2.2, Eq. (7.6)](https://neuronaldynamics.epfl.ch/online/Ch7.S2.html).
