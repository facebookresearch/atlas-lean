# Neural operator integral-kernel architecture

A neural operator generalizes finite-dimensional feedforward neural networks to function spaces by composing a pointwise lifting layer, $L$ hidden layers combining local affine maps with nonlocal integral kernel operators $\mathcal{K}_\ell$, and a pointwise projection layer.

Let $D \subset \mathbb{R}^d$ be a bounded open domain (or periodic torus $\mathbb{T}^d$), let $d_a, d_u, d_v \ge 1$ be input, output, and hidden channel dimensions, let $L \ge 1$ be the number of hidden layers, and let $\sigma : \mathbb{R} \to \mathbb{R}$ be a globally Lipschitz scalar activation function acting pointwise (with globally Lipschitz pointwise maps $P$ and $Q$ below). A **Neural Operator** $\mathcal{G}_\theta$ from $\mathcal{X}(D; \mathbb{R}^{d_a})$ to $\mathcal{Y}(D; \mathbb{R}^{d_u})$ is defined as the composition

$$
\mathcal{G}_\theta = \mathcal{Q} \circ \mathcal{H}_L \circ \dots \circ \mathcal{H}_1 \circ \mathcal{P},
$$

where:

**(1) Lifting and projection layers.** $\mathcal{P} : v(x) \mapsto P(v(x), x)$ lifts an input function $a : D \to \mathbb{R}^{d_a}$ pointwise to $v_0 : D \to \mathbb{R}^{d_v}$, and $\mathcal{Q} : v_L(x) \mapsto Q(v_L(x))$ projects the final hidden state pointwise to $u : D \to \mathbb{R}^{d_u}$ (each realized by a local affine map or pointwise neural network).

**(2) Nonlocal integral-kernel hidden layers.** Each layer $\mathcal{H}_\ell$ ($\ell = 1, \dots, L$) maps $v_{\ell - 1} : D \to \mathbb{R}^{d_v}$ to $v_\ell : D \to \mathbb{R}^{d_v}$ via

$$
v_\ell(x) = \sigma\Bigl( W_\ell v_{\ell - 1}(x) + b_\ell(x) + (\mathcal{K}_\ell v_{\ell - 1})(x) \Bigr),
$$

where $W_\ell \in \mathbb{R}^{d_v \times d_v}$ is a pointwise linear transformation, $b_\ell \in L^2(D; \mathbb{R}^{d_v})$ is a bias function, and $\mathcal{K}_\ell$ is a bounded linear integral operator with Hilbert–Schmidt kernel $\kappa_\ell \in L^2(D \times D; \mathbb{R}^{d_v \times d_v})$:

$$
(\mathcal{K}_\ell v)(x) = \int_D \kappa_\ell(x, y)\, v(y)\,dy.
$$

Because the pointwise matrix $W_\ell$, the bias function $b_\ell$, and the kernel $\kappa_\ell$ are parameterized independently of any spatial grid size, $\mathcal{G}_\theta$ acts as a well-defined operator from $L^2(D; \mathbb{R}^{d_a})$ to $L^2(D; \mathbb{R}^{d_u})$ independently of any spatial mesh.

## Depends on

- [Nonlinear operator learning in Banach spaces](nonlinear-operator-learning-in-banach-spaces.md)

## Proof depends on

None.

## Sources

- [N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. Stuart and A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces With Applications to PDEs*, J. Mach. Learn. Res. 24(89) (2023), 1–97](https://jmlr.org/papers/v24/21-1524.html), Sections 3 and 9.1.
