# Kumar-Platini-Kulkarni theorem: exact steady-state protein distributions for bursty expression with feedback

For stochastic gene expression with geometric translational bursts and feedback on the burst frequency, the stationary protein distribution has an exact closed form obtained through a queueing-theory mapping.

Let the protein number $n\in\mathbb N$ evolve as a Markov chain with degradation at rate $\mu n$ and bursts arriving at rate $k(n)>0$, each burst adding a geometrically distributed number $B$ of proteins with $\Pr[B=j]=(1-q)q^{j}$, $j\ge0$, mean burst size $b=q/(1-q)$, $0<q<1$. Assume the chain is positive recurrent with stationary law $\pi$.

**Theorem (Kumar, Platini and Kulkarni, 2014).** Under the hypotheses above, the stationary law satisfies the balance relation obtained from the queueing mapping, which yields the exact distribution; for the feedback forms considered in the source, including burst frequencies given by rational functions of $n$, $\pi$ is given explicitly, and in the absence of feedback it is negative binomial:

$$
k(n)\equiv k_0:\qquad \pi(n)=\binom{n+r-1}{n}(1-q)^{r}q^{n},\qquad r=\frac{k_0}{\mu}.
$$

The source shows that the bursty model with feedback has the same stationary law as a non-bursty birth-death model with an explicit effective birth rate, which gives the closed forms and moments for both positive and negative feedback.

## Depends on

- [Chemical master equation for stochastic reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/chemical-master-equation.md)

## Proof depends on

- [Chemical master equation for stochastic reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/chemical-master-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bursty production with feedback-regulated burst frequency and its master equation.
2. Generating-function or level-crossing balance relations.
3. Exact solution via the queueing-theory mapping to an equivalent birth-death process.
4. Moments and special cases of positive and negative feedback.

## Sources

- [N. Kumar, T. Platini and R. V. Kulkarni, *Exact distributions for stochastic gene expression models with bursting and feedback*, Physical Review Letters 113 (2014), 268105.](https://doi.org/10.1103/PhysRevLett.113.268105)
