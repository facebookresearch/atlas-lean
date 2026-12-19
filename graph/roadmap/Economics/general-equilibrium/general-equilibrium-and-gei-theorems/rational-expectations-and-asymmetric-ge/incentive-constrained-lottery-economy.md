# Incentive-constrained lottery economy

An incentive-constrained lottery economy is a private-information economy in which agents trade probability distributions over contractual outcomes, and each consumption set is the set of lotteries satisfying linear technology and incentive constraints, so the economy is convex.

**Setting.** There are finitely many types $\theta\in\Theta$; type $\theta$ is a continuum of agents of mass $\lambda_\theta>0$, with $\sum_{\theta\in\Theta}\lambda_\theta=1$. An outcome is a triple $(a,q,c)\in A\times Q\times C$, where $A$ is a finite nonempty set of privately chosen actions, $Q\subset\mathbb{R}^L_+$ a finite set of publicly observed outputs and $C\subset\mathbb{R}^L_+$ a finite nonempty set of consumption bundles; write $N=|A\times Q\times C|$. After action $a$, an agent of type $\theta$ produces $q$ with probability $\pi_\theta(q\mid a)$, and full support is assumed: $\pi_\theta(q\mid a)>0$ for all $a\in A$, $q\in Q$. Preferences are given by a Bernoulli utility $u_\theta:A\times C\to\mathbb{R}$.

**Definition (Incentive-constrained lottery economy).** A lottery is a vector $x\in\mathbb{R}^N_+$ with $\sum_{a,q,c}x(a,q,c)=1$. It is admissible for type $\theta$ if it is technologically consistent,

$$
\sum_{c\in C}x(a,q,c)=\pi_\theta(q\mid a)\sum_{q'\in Q}\sum_{c\in C}x(a,q',c)\qquad\text{for all }a\in A,\ q\in Q,
$$

and incentive compatible: for every recommended action $a\in A$ and every deviation $a'\in A$,

$$
\sum_{q\in Q}\sum_{c\in C}x(a,q,c)\,u_\theta(a,c)\ \ge\ \sum_{q\in Q}\sum_{c\in C}x(a,q,c)\,\frac{\pi_\theta(q\mid a')}{\pi_\theta(q\mid a)}\,u_\theta(a',c).
$$

The consumption set $X_\theta$ is the set of admissible lotteries, with expected utility $U_\theta(x)=\sum_{a,q,c}x(a,q,c)\,u_\theta(a,c)$. An allocation $(x_\theta)_{\theta\in\Theta}\in\prod_\theta X_\theta$ is feasible if

$$
\sum_{\theta\in\Theta}\lambda_\theta\sum_{a,q,c}x_\theta(a,q,c)\,(c-q)\le 0\quad\text{in }\mathbb{R}^L.
$$

A feasible allocation is incentive-constrained Pareto optimal if no feasible allocation gives every type at least its utility $U_\theta$ and some type strictly more. A competitive equilibrium is a lottery price vector $p\in\mathbb{R}^N$ and a feasible allocation such that each $x_\theta$ maximizes $U_\theta$ on $\{x\in X_\theta:p\cdot x\le 0\}$ and the aggregate $y=\sum_\theta\lambda_\theta x_\theta$ maximizes the intermediaries' profit $p\cdot y$ on the cone $Y=\{y\in\mathbb{R}^N_+:\sum_{a,q,c}y(a,q,c)(c-q)\le 0\}$.

**Remarks.** Each $X_\theta$ is a compact convex polytope, and it is nonempty: for fixed $c\in C$, an action $a$ maximizing $u_\theta(\cdot,c)$ and $x(a,q,c)=\pi_\theta(q\mid a)$ give an admissible lottery. Since $U_\theta$ is linear, the lottery economy is convex even when the contracting problem is not. In adverse-selection versions agents also report types, and truth-telling constraints compare lotteries of different types, so they are not restrictions on one type's consumption set.

## Depends on

None.

## Proof depends on

None.

## Sources

- Prescott, E. C. and Townsend, R. M. (1984). Pareto optima and competitive equilibria with adverse selection and moral hazard. *Econometrica* 52(1), 21-45.
- Companion paper by the same authors: [Prescott and Townsend (1984), General competitive analysis in an economy with private information, *International Economic Review* 25(1), 1-20](https://doi.org/10.2307/2648863).
