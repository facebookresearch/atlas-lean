# McFadden generalized extreme value models are random utility

McFadden's generalized extreme value theorem turns any homogeneous generating function with alternating mixed partials into an additive random utility model with closed-form choice probabilities, covering logit and nested logit.

**Setting.** There are $n\ge2$ alternatives with systematic utilities $v\in\mathbb{R}^n$ and $y_i=e^{v_i}$. Let $G:[0,\infty)^n\to[0,\infty)$ be continuous and satisfy: (i) $G(\alpha y)=\alpha G(y)$ for $\alpha>0$; (ii) $G(y)\to\infty$ as $y_i\to\infty$ with the other coordinates fixed, for each $i$; (iii) for distinct indices $i_1,\dots,i_k$ the mixed partial $\partial^kG/\partial y_{i_1}\cdots\partial y_{i_k}$ exists on the positive orthant $(0,\infty)^n$ and is nonnegative there for odd $k$ and nonpositive for even $k$. (No derivatives are required at the boundary: $G(y)=\sqrt{y_1^2+y_2^2}$, a nest with $\lambda=\tfrac12$, has no such second derivative at the origin.) Write $G_i=\partial G/\partial y_i$.

**Theorem (McFadden 1978).** The function

$$
F(\varepsilon)=\exp\bigl(-G(e^{-\varepsilon_1},\dots,e^{-\varepsilon_n})\bigr)
$$

is a multivariate distribution function, and if $U_i=v_i+\varepsilon_i$ with $\varepsilon\sim F$, then

$$
\Pr\bigl(U_i>U_j\ \forall j\ne i\bigr)=\frac{y_iG_i(y)}{G(y)},\qquad \mathbb{E}\max_iU_i=\ln G(y)+\gamma_E,
$$

where $\gamma_E$ is Euler's constant. $G(y)=\sum_iy_i$ gives logit; $G(y)=\sum_k\bigl(\sum_{i\in N_k}y_i^{1/\lambda_k}\bigr)^{\lambda_k}$ with $0<\lambda_k\le1$ and a partition $(N_k)$ gives nested logit.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

- [Williams–Daly–Zachary theorem](williams-daly-zachary.md)

## Expansion

- Show that (ii) and (iii) make $F$ nondecreasing with nonnegative mixed differences and the correct limits, so $F$ is a distribution function with Gumbel-type margins.
- Homogeneity gives $\max_iU_i$ a Gumbel law with location $\ln G(y)$, yielding the expected maximum.
- Differentiate the expected maximum: by the Williams–Daly–Zachary theorem its gradient in $v$ is the vector of choice probabilities, and the chain rule gives $y_iG_i/G$. That theorem is stated for absolutely continuous laws, but no density is needed here: the right and left derivatives of $\mathbb{E}\max_jU_j$ in $v_i$ are the probabilities that $U_i\ge U_j$, respectively $U_i>U_j$, for all $j\ne i$. They agree because $\ln G$ has a partial derivative in $v_i$, so ties at the top have probability zero.

## Sources

- McFadden, D. (1978), Modelling the choice of residential location, in Karlqvist, Lundqvist, Snickars and Weibull (eds.), Spatial Interaction Theory and Planning Models, North-Holland.
- Related later work on random-utility demand models: [Instability in mixed logit demand models](https://doi.org/10.1016/j.jocm.2022.100353), Journal of Choice Modelling 43 (2022), 100353.
- Related: [On the Formation of Travel Demand Models and Economic Evaluation Measures of User Benefit](https://doi.org/10.1068/a090285) — Williams, H. C. W. L. (1977), Environment and Planning A 9, 285–344.
