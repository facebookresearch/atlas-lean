# Webb's asynchronous exponential growth theorem for structured populations

This node covers G. F. Webb's operator-theoretic characterization (1987) of *asynchronous exponential growth* (AEG) for linear age-, size-, and maturity-structured population models, following his monograph (1985). A strongly continuous semigroup $(T(t))_{t \ge 0}$ of bounded linear operators on a Banach space $X$ (such as $L^1(0, \infty)$), with infinitesimal generator $A$, has asynchronous exponential growth with intrinsic growth constant $\lambda_0 \in \mathbb{R}$ if there is a nonzero finite-rank operator $P_0$ on $X$ such that, in the operator norm,

$$
\lim_{t \to \infty} \bigl\lVert e^{-\lambda_0 t}\, T(t) - P_0 \bigr\rVert = 0.
$$

Webb gives necessary and sufficient conditions for AEG in terms of the generator: $(T(t))$ has AEG with constant $\lambda_0$ exactly when (i) its essential growth bound $\omega_1(T)$, the growth bound of $T(t)$ modulo compact operators, satisfies $\omega_1(T) < \lambda_0$; (ii) $\lambda_0$ is strictly dominant in the spectrum of $A$, with a spectral gap: $\operatorname{Re} \lambda < \lambda_0$ for every other $\lambda \in \sigma(A)$; and (iii) $\lambda_0$ is a simple pole (a pole of order one) of the resolvent $R(\lambda, A)$. Then $P_0$ is the residue of $R(\lambda, A)$ at $\lambda_0$, the spectral projection onto the finite-dimensional eigenspace $\ker(\lambda_0 - A)$. This generalizes the Sharpe–Lotka–Feller renewal theorem to infinite-dimensional structured cell and demographic models.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of strongly continuous semigroups $(T(t))$ on $L^1$, the essential growth bound $\omega_1(T)$, and asynchronous exponential growth (AEG) in the operator norm with a nonzero finite-rank limit $P_0$.
2. Proof of Webb's characterization: AEG with constant $\lambda_0$ holds iff $\omega_1(T) < \lambda_0$, $\lambda_0$ is strictly dominant in $\sigma(A)$, and $\lambda_0$ is a simple pole of the resolvent, with $P_0$ its residue. For a positive irreducible semigroup on a Banach lattice with $\omega_1(T) < s(A) = \lambda_0$, the limit has rank one, $P_0 f = \langle \varphi, f \rangle u$ with $u$ a quasi-interior point of the positive cone and $\varphi$ a strictly positive functional (Engel–Nagel 2006, Theorem VI.3.5).
3. Application to the linear McKendrick–von Foerster age-structured semigroup and the Bell–Anderson size-structured cell-division semigroup.

## Sources

- G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New York, 1985.
- G. F. Webb, "An operator-theoretic formulation of asynchronous exponential growth", *Transactions of the American Mathematical Society* 303 (1987), 751–763.
- K.-J. Engel and R. Nagel, *A Short Course on Operator Semigroups*, Universitext, Springer, New York, 2006, Theorem VI.3.5 (positive irreducible case, rank-one limit).
