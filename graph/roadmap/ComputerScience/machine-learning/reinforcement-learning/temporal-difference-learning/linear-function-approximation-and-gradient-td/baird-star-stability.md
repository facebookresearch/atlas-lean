# Semi-gradient divergence and residual-gradient convergence on Baird's seven-state star

Use the seven-state star with $\gamma=0.99$, features $x(s)$, feature matrix $X$
with rows $x(s)^\top$, and estimates $v_w=Xw$ for $w\in\mathbb R^8$. Write $I_8$
for the identity matrix and put

$$
A=\frac17\sum_{s=1}^7 x(s)\bigl(\gamma x(7)-x(s)\bigr)^\top,
$$

so that the synchronous semi-gradient sweep with step size $\alpha>0$ is
$w_{k+1}=(I_8+\alpha A)w_k$. Let $J$ be the mean squared Bellman residual and
$H=\nabla^2 J$ its Hessian, a constant matrix because $J$ is quadratic.

**Theorem.**

1. The rows of $X$ are linearly independent, so $X$ has rank seven. Every value
   vector equals $Xw$ for some $w$; in particular the target policy's value, which
   is zero, equals $Xw$ at $w=0$.
2. The matrix $A$ has the real eigenvalue $\kappa=(183+\sqrt{23089})/1400\approx0.239$.
   Let $y\in\mathbb R^8$ satisfy $y^\top A=\kappa y^\top$. For every $\alpha>0$ and
   every $w_0$ with $y^\top w_0\ne0$, the sweep satisfies $\|w_k\|\to\infty$. The
   initialization $w_0=(1,1,1,1,1,1,10,1)^\top$ meets this condition for some such $y$.
3. The matrix $H$ is positive semidefinite with largest eigenvalue
   $\lambda_{\max}(H)>0$. For every $0<\alpha<2/\lambda_{\max}(H)$ and every
   $w_0\in\mathbb R^8$, the residual-gradient iterates $w_{k+1}=w_k-\alpha\nabla J(w_k)$
   converge to some $w_\infty$ with $J(w_\infty)=0$.

## Remarks

The source's claims beyond the statement above. Sutton and Barto (§11.2, p. 262)
report that sampled semi-gradient off-policy TD(0) diverges on this example for
every positive step size, and that the synchronous sweep is unstable as well.
Their Figure 11.2 shows both procedures at $\alpha=0.01$ from
$w_0=(1,1,1,1,1,1,10,1)^\top$: one sampled trajectory (left) and the deterministic
sweep (right). The theorem above concerns only the deterministic sweep.

## Expansion

- Clause 1: compute the rank of $X$.
- Clause 2: restrict $A$ to the invariant subspace where the first six coordinates
  agree, find $\kappa$ as a root of the restricted characteristic polynomial, and
  show that $y^\top w_k=(1+\alpha\kappa)^k y^\top w_0$ for a left eigenvector $y$.
  The matrix is the one of the update of Schoknecht and Merke (§2, PDF p. 3, (2)–(3))
  for one zero-reward transition from each state to state $7$: with $F=X$ and $G$ the
  matrix whose rows all equal $x(7)^\top$, it has the sign of $F^\top(\gamma G-F)$,
  and the uniform sweep divides it by seven, so $7A=F^\top(\gamma G-F)$. Schoknecht and
  Merke (§4, PDF p. 5) list TD(0) eigenvalues for this example in another ordering of
  the weights and without the factor $1/7$; compare them with the eigenvalues of $7A$.
- Clause 3: compute $H$ and $\lambda_{\max}(H)$, check that $\nabla J$ is
  $\lambda_{\max}(H)$-Lipschitz and that $J(0)=0$, and apply convergence of gradient
  descent by averaged iteration.
- Not part of the statement: the divergence of sampled, importance-weighted TD(0)
  for each constant step size, with its mode of divergence and the initial weights
  it needs.

## Depends on

- [Baird's seven-state star](baird-seven-state-star.md)
- [Semi-gradient updates on Baird's seven-state star](baird-semi-gradient-updates.md)
- [Mean squared Bellman residual on Baird's seven-state star](baird-mean-squared-bellman-residual.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Rank of a matrix](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Value of a stochastic policy](../../stochastic-policies-and-discounted-occupancy/stoch-value.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Hessian matrix](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Largest eigenvalue](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-max.md)
- [Gradient descent with a step schedule](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-trajectory.md)

## Proof depends on

- [Matrix form of a synchronous linear TD(0) update](synchronous-linear-td-update.md)
- [Convergence of gradient descent by averaged iteration](../../../../../Analysis/fixed-point-theory/gradient-descent-as-averaged-iteration.md)

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors’ 2020 PDF, §11.2, pp. 261–262, Figures 11.1–11.2 and (11.9) (features, target value, instability report and initialization); §11.5, p. 272 (residual gradient).
- L. Baird, [*Residual Algorithms: Reinforcement Learning with Function Approximation*](http://www.leemon.com/papers/1995b.pdf), ICML 1995, author’s corrected copy dated 15 July 1995, §§3–4, PDF pp. 2–3 (six-state precursor and residual objective).
- R. Schoknecht and A. Merke, [*Convergent Combinations of Reinforcement Learning with Linear Function Approximation*](https://proceedings.neurips.cc/paper_files/paper/2002/file/cd3afef9b8b89558cd56638c3631868a-Paper.pdf), Advances in Neural Information Processing Systems 15 (NIPS 2002), §2, PDF p. 3, (2)–(3), and §4, PDF p. 5 (synchronous matrices and spectral analysis of the seven-state example).
- E. K. Ryu and W. Yin, [*Large-Scale Convex Optimization: Algorithms and Analyses via Monotone Operators*](https://large-scale-book.mathopt.com/LSCOMO.pdf), Cambridge University Press, 2022, authors’ PDF compiled 20 April 2023, §2.4.3, p. 38, (2.5) (general gradient descent bound).
