# State-wise reserve recursion with variable discounts

Let $S$ be a finite nonempty set of states and $n\ge0$ an integer horizon. For each integer date $0\le k<n$, let $p(k)$ be a stochastic matrix on $S$: its entries are nonnegative and each row sums to one. Use the path payments and discount convention of the first-step split. Thus $a_j(k)=b_j(k)-\pi_j(k)$ is the net state payment at date $0\le k\le n$ with $\pi_j(k)\ge0$, and $a_{jl}(k)$ is paid for a transition from $j$ to $l$ ending at date $1\le k\le n$, with $a_{jj}(k)=0$. All payments are real. The discount from $k+1$ to $k$ uses the factor $v_j(k)>0$ of the state $j$ at $k$.

Start in state $s$ at date $\tau\in\{0,\ldots,n\}$. For a path $x=(s,x_{\tau+1},\ldots,x_n)$ with $x_\tau=s$, let $L_\tau(x)$ include the initial state payment and only transitions ending strictly after $\tau$. A payment at date $m$ is multiplied by $\prod_{k=\tau}^{m-1}v_{x_k}(k)$. Define the path weight and the state-wise reserve by

$$
P_\tau^s(x)=\prod_{k=\tau}^{n-1}p_{x_k x_{k+1}}(k),\qquad
W_\tau^s=\sum_{x:\,x_\tau=s}P_\tau^s(x)L_\tau(x),
$$

where the sum runs over all choices of the remaining $n-\tau$ states, and empty products are one. This is the expected discounted loss for the chain started at $(\tau,s)$, not conditioning on a possibly null event for a chain started earlier.

Then $W_n^s=a_s(n)$ for every $s\in S$. For $0\le\tau<n$,

$$
W_\tau^s=a_s(\tau)+v_s(\tau)\sum_{j\in S}p_{sj}(\tau)\bigl(a_{sj}(\tau+1)+W_{\tau+1}^j\bigr).
$$

For $n=0$ only the terminal formula applies. When all factors equal $v=1/(1+i)$ for $i>-1$, $W_\tau^s$ equals the flat-rate reserve $V_\tau^s$.

## Depends on

- [First-step split of discounted path payments](first-step-split-of-discounted-path-payments.md), for the loss and the timing of both kinds of payments
- [State-wise actuarial reserve in a discrete-time Markov chain model](state-wise-reserve-in-a-markov-chain-model.md), for the path law and the flat-rate reserve
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- `Finset.Ico` and `Finset.prod` for the path weights

## Proof depends on

- [First-step split of discounted path payments](first-step-split-of-discounted-path-payments.md), for the terminal value and the split of the loss on each path
- [First-step decomposition of path sums of a time-inhomogeneous chain](../../../Probability/markov-chains/chapman-kolmogorov-equations/first-step-decomposition-of-path-sums.md), for the total weight $1$ and for the recursion, transitions of probability $0$ included
- [Discounted path loss with a constant discount factor](path-loss-with-a-constant-discount-factor.md), for the agreement with the flat-rate reserve

## Related topics

- [Backward recursion for state-wise reserves in a discrete-time Markov chain model](backward-recursion-for-state-wise-reserves.md), the flat-rate case

## Expansion

The normalization of the path weights, the recursion for sums over paths and the comparison with the flat-rate model have pages, listed above. It remains to look for a published form of the recursion with discount factors that depend on the state and the date, and to compare the conventions with it.

## Sources

- The variable-discount recursion and the comparison with the flat-rate model are derived here. The two linked flat-rate pages supply the model and its special case only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Fin.consEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/Tuple/Basic.lean#L183-L187) and [Equiv.sum_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L742-L744), for the finite reindexing.
