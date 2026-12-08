# Generator of the pruned lookdown ancestral selection graph line count

Use the two-type model of the [type of the common ancestor under selection and mutation](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/common-ancestor-type-distribution.md) in the convention of Lenz, Kluth, Baake and Wakolbinger: types $0$ (beneficial) and $1$, the diffusion limit of a Moran model in which type $0$ reproduces at relative rate $1+s_N$, with $Ns_N\to\sigma\ge0$, and mutation to type $j$ at rate $u_N\nu_j$, with $Nu_N\to\theta\ge0$, where $\nu_0,\nu_1\ge0$ and $\nu_0+\nu_1=1$. The frequency $x$ of type $0$ is then a Wright–Fisher diffusion with drift $(1-x)\theta\nu_0-x\theta\nu_1+\sigma x(1-x)$ and diffusion coefficient $2x(1-x)$. In this convention the ancestral selection graph line count jumps from $k$ to $k-1$ at rate $k(k-1)$ and from $k$ to $k+1$ at rate $k\sigma$.

The pruned lookdown ancestral selection graph has its lines at levels $0,1,\ldots,L$; let $L\in\mathbb N_0$ be the level of its top line (so it has $L+1$ lines). Backwards in time, $L$ is a continuous-time Markov chain on $\mathbb N_0$ with the following transition rates: from $n=0$ the only jump is to $1$, at rate $\sigma$; for $n\ge1$,

$$q(n,n+1)=(n+1)\sigma,\qquad q(n,n-1)=n(n+1)+n\theta\nu_1+\theta\nu_0,\qquad q(n,n-\ell)=\theta\nu_0\quad(2\le\ell\le n),$$

and all other off-diagonal rates are zero. Its total exit rate from $n\ge1$ is $n(n+1)+n\theta+(n+1)\sigma$. With the diagonal equal to minus the exit rate, the rate-matrix action on $f:\mathbb N_0\to\mathbb R$ is, for $n\ge1$,

$$(\mathcal G f)(n)=(n+1)\sigma\,[f(n+1)-f(n)]+\bigl(n(n+1)+n\theta\nu_1\bigr)[f(n-1)-f(n)]+\theta\nu_0\sum_{m=0}^{n-1}[f(m)-f(n)],$$

and $(\mathcal G f)(0)=\sigma\,[f(1)-f(0)]$. Each row has finite support, so this expression is pointwise defined; it does not specify the domain of a generator defined by differentiation of a semigroup.

Without mutation ($\theta=0$) the jumps are $n\to n+1$ at rate $(n+1)\sigma$ and $n\to n-1$ at rate $(n+1)n$, so $L+1$ is the ancestral selection graph line count of this convention. Run at half speed, it is the [ancestral selection graph line count](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/realized-asg-line-counting-process-countable-ctm.md) with birth rate $\sigma'k$ and death rate $\binom k2$, where $\sigma'=\sigma/2$.

## Depends on

- [Type of the common ancestor under selection and mutation](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/common-ancestor-type-distribution.md)

## Proof depends on

- [The ancestral selection graph line count as a non-explosive chain](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/realized-asg-line-counting-process-countable-ctm.md)
- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Expansion

The cited author manuscript numbers levels from $1$: its top level $L_r$ is also its line count. Here the levels are numbered from $0$, so the top level is $L=L_r-1$. To translate equation (9), subtract one from both the starting and the destination states: its count $k$ is our $n+1$, and its range $2\le\ell<k$ becomes $2\le\ell\le n$. The downward rule only applies when the destination exists. At one line (our $n=0$), no mark can send the count to zero lines, even when $\theta\nu_0>0$.

In the marked-event construction of §§4.2 and 5.1–5.2, work backwards from a configuration with levels $0,\ldots,n$ occupied in our numbering and one immune line. Group the marks by the new top level:

- Each of the $n+1$ lines branches at rate $\sigma$, raising the top by one.
- For each pair of distinct occupied levels $i<j$, the coalescence clock has rate $2$. Coalescence removes one line and the higher lines shift down, so the total rate of this contribution to $n-1$ is $2\binom{n+1}{2}=n(n+1)$.
- A type-1 mark on a non-immune line deletes that line, lowering the top by one. There are $n$ such lines, regardless of which line is immune, so the total is $n\theta\nu_1$. A type-1 mark on the immune line moves it to the top rather than deleting it, so the count does not change.
- A type-0 mark at level $m<n$ removes every line above $m$ and makes the line at $m$ immune. Each such $m$ contributes rate $\theta\nu_0$ to the jump $n\to m$. A mark at the top can change the immune designation but not the count. The case $m=n-1$ contributes to the same destination as coalescence and deletion.

For a fixed $n$, the combined mark rate is fixed and finite, since the clocks run on all occupied levels, including the immune line. The summed rate for each new count does not depend on the immune designation. Condition on successive marks until the count changes: after a count-preserving mark, the next mark has the same exponential waiting-time parameter and the same probabilities by destination. Thus count-preserving marks do not enter the exit rate: the holding time and next changed value have the laws given by the summed count-changing rates, with no change at zero total rate. This is the count-level argument for the Markov property in equation (9).

At $n=0$, there are no pairs and no non-immune lines or levels below the top. The row is $q(0,1)=\sigma$, $q(0,0)=-\sigma$ with all other entries zero; if $\sigma=0$, state zero is absorbing. For $n\ge1$, the exit rate counts $n$ type-0 destinations, so the two mutation contributions sum to $n\theta(\nu_0+\nu_1)=n\theta$. This makes every row finite, with nonnegative off-diagonal entries and row sum zero, as needed for the minimal jump-chain construction. To match the unpruned count when $\theta=0$, shift the state by one and then halve both rates to compare with the convention using $\binom k2$.

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, [*Looking down in the ancestral selection graph: a probabilistic approach to the common ancestor type distribution*](https://doi.org/10.1016/j.tpb.2015.01.005), *Theoretical Population Biology* 103 (2015), 27–37. [Author manuscript, arXiv:1409.0642v2](https://arxiv.org/abs/1409.0642v2). See §2.1 for the model, §2.2, equation (1) and footnote 4 for the original line count and clock convention, §4.2 for the mark rates, and §§5.1–5.2, Fig. 12 and equation (9) for pruning and the resulting transitions.
