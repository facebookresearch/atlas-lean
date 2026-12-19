# Three-layer MDPs with self-loops

Fix positive integers $K,L$ and a discount $0\le\gamma<1$. The first layer is a set $S$ of $K$ states, each with the same set $A$ of $L$ actions. For every $z=(x,a)\in S\times A$ there are two further states $y_z$ and $b_z$, one in each of the other two layers. All these states are distinct and each has just one action, written $\ast$. Actions are available per state: the set of available pairs is

$$
Z=\{(x,a):x\in S,\ a\in A\}\cup\{(y_z,\ast):z\in S\times A\}\cup\{(b_z,\ast):z\in S\times A\},
$$

and transitions and rewards are defined only on $Z$. Thus the number of available state-action pairs is $|Z|=N=3KL$.

For a common parameter $u\in[0,1]$, the process $M(u)$ has the following rewards and transitions:

- At $x$, action $a$ pays zero and goes to $y_z$ with probability one.
- At $y_z$, the reward is one. The next state is $y_z$ with probability $u$ and $b_z$ with probability $1-u$.
- At $b_z$, the reward is zero and the next state is $b_z$ with probability one.

The two alternatives in the lower-bound construction are $M_0=M(p)$ and $M_1=M(p+\alpha)$ with $0<p<p+\alpha\le 1$.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)

## Proof depends on

None.

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, §2 (pp. 327–328) for the discount and §4.2, Figure 1 and the definition of $\mathcal M^*$ (pp. 342–343) for the layers, rewards, transitions and two alternatives.
