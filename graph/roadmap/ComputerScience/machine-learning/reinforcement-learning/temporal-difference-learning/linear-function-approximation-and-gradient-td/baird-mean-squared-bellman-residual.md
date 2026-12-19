# Mean squared Bellman residual on Baird's seven-state star

Use the target policy on the seven-state star. For $w\in\mathbb R^8$, the Bellman
residual at state $s$ is the target policy's one-step prediction minus the current
estimate, $\delta_w(s)=\gamma v_w(7)-v_w(s)$, where $\gamma=0.99$ and
$v_w(s)=x(s)^\top w$. With uniform state weights the objective is

$$
J(w)=\frac{1}{7}\sum_{s=1}^7 \delta_w(s)^2.
$$

The full residual-gradient step of size $\alpha>0$ is $w\mapsto w-\alpha\nabla J(w)$,
with the derivative taken through both value estimates in the residual.

## Depends on

- [Baird's seven-state star](baird-seven-state-star.md)
- [Bellman operator of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Gradient descent with a step schedule](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-trajectory.md)

## Proof depends on

None.

## Sources

- L. Baird, [*Residual Algorithms: Reinforcement Learning with Function Approximation*](http://www.leemon.com/papers/1995b.pdf), ICML 1995, author’s corrected copy dated 15 July 1995, §4, PDF p. 3, (4)–(6) (deterministic Bellman residual, mean square and residual gradient).
- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors’ 2020 PDF, §11.2, pp. 261–262 (target and weighting); §11.4, pp. 268–269, (11.17)–(11.20) (mean square); §11.5, p. 272 (differentiating the expected error).
- E. K. Ryu and W. Yin, [*Large-Scale Convex Optimization: Algorithms and Analyses via Monotone Operators*](https://large-scale-book.mathopt.com/LSCOMO.pdf), Cambridge University Press, 2022, authors’ PDF compiled 20 April 2023, §2.4.3, p. 38 (step size multiplying the gradient of the objective as written).
