# Training encodes normalized flat sine constraints

Let $C$ be a finite system of flat real constraints with $\sin$ as the only additional function. In each inversion constraint $xy+1=0$, the variables $x$ and $y$ are distinct, and no variable occurs in two different inversion constraints. In polynomial time one can construct a feedforward training instance such that

$$
C\text{ has a real solution}
\quad\Longleftrightarrow\quad
\text{the training instance has a satisfying choice of weights}.
$$

The construction uses only identity and sine activations, no active biases, and at most three data points with entries in $\{0,1\}$. Inactive weights are fixed at one. The comparison is equality to zero total cost, with a nonnegative cost that vanishes exactly when the predicted and prescribed output tuples agree.

## Depends on

- [Feasibility of flat real constraints](flat-real-constraints.md)
- [The neural network training problem](../neural-network-training-problem.md)
- [Polynomial-time many-one reducibility](../../../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [Zero total cost characterizes exact training-data fit](zero-cost-exact-fit.md)

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, pp. 12282–12284, the construction in the proof of Theorem 18, Figure 1 and the data points $d_a,d_l,d_r$; the sine specialization in Corollary 20.
