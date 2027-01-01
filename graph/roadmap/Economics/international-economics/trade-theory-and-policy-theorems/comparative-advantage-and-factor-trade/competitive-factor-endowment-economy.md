# Competitive constant-returns economy with factor endowments

A competitive economy that turns $m$ primary factors into $n$ goods under constant returns. It is summarized by unit cost functions, the GDP (revenue) function, and the zero-profit and full-employment conditions that jointly determine outputs and factor prices.

**Setting.** Goods are indexed by $j=1,\dots,n$ and primary factors by $i=1,\dots,m$, with $n,m\ge 1$. The economy has a factor endowment $v\in\mathbb{R}^m_{+}$ with $v\neq 0$ and faces goods prices $p\in\mathbb{R}^n_{+}\setminus\{0\}$. Good $j$ is produced by a nonjoint constant-returns production function $f_j:\mathbb{R}^m_{+}\to\mathbb{R}_{+}$ that is continuous, nondecreasing, concave and positively homogeneous of degree one. Its unit cost function is

$$
c_j(w)=\inf\{w\cdot x:\ x\in\mathbb{R}^m_{+},\ f_j(x)\ge 1\},\qquad w\in\mathbb{R}^m_{+}.
$$

Assume each good is producible, so the infimum is finite. In the equilibrium definition require an attaining unit technique only for each active good, and take the input of each inactive good to be zero. The infimum is attained when $w$ is strictly positive. The unit cost is concave, nondecreasing and positively homogeneous of degree one in factor prices $w$. A cost-minimizing input vector per unit of good $j$ is written $a_j(w)=(a_{1j}(w),\dots,a_{mj}(w))$; at strictly positive $w$ where $c_j$ is differentiable, $a_{ij}(w)=\partial c_j(w)/\partial w_i$ (Shephard's lemma).

**Definition (Competitive factor-endowment economy).** The feasible output set is

$$
Y(v)=\Big\{y\in\mathbb{R}^n_{+}:\ \exists\,x_1,\dots,x_n\in\mathbb{R}^m_{+}\ \text{with}\ y_j\le f_j(x_j)\ \text{for all}\ j\ \text{and}\ \sum_{j=1}^n x_j\le v\Big\},
$$

and the GDP function is

$$
G(p,v)=\max\{p\cdot y:\ y\in Y(v)\}.
$$

A competitive production equilibrium at prices $p$ is a pair $(y,w)\in\mathbb{R}^n_{+}\times\mathbb{R}^m_{+}$ together with unit input vectors $a_j(w)$ such that:

- zero profit: $p_j\le c_j(w)$ for every $j$, with equality whenever $y_j>0$;
- full employment: $\sum_{j=1}^n a_{ij}(w)\,y_j\le v_i$ for every $i$, with equality whenever $w_i>0$.

**Conventions.** In equilibrium $p\cdot y=w\cdot v=G(p,v)$. At strictly positive $p$ and $v$ where $G$ is differentiable, $y=\nabla_p G(p,v)$ and $w=\nabla_v G(p,v)$. For a positive variable $x$, the hat $\hat x=dx/x$ denotes a proportional change. In the two-good, two-factor case with capital $K$ and labor $L$, good $1$ is capital-intensive at $w$ when $a_{K1}(w)\,a_{L2}(w)>a_{K2}(w)\,a_{L1}(w)$, that is $a_{K1}(w)/a_{L1}(w)>a_{K2}(w)/a_{L2}(w)$ if both labor coefficients are positive, and the economy is diversified when both outputs are positive.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dixit & Norman (1980), Theory of International Trade, Cambridge University Press](https://doi.org/10.1017/cbo9780511628627)
