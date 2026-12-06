# Barron's dimension-free $O(m^{-1/2})$ approximation bound

Every function in the Fourier Barron class $\Gamma_{C, B_r}$ is approximated in $L^2(\mu)$ by an $m$-neuron single-hidden-layer sigmoidal network with squared error at most $(2rC)^2 / m$, independently of the ambient dimension $d$.

Let $d \ge 1$, let $r > 0$, let $B_r = \{x \in \mathbb{R}^d : \|x\|_2 \le r\}$, and let $\mu$ be a probability measure supported on $B_r$. Let $f : B_r \to \mathbb{R}$ belong to the Fourier Barron class with finite constant $C_f = C_{f, B_r} < \infty$. Let $\sigma : \mathbb{R} \to \mathbb{R}$ be any bounded measurable sigmoidal function ($\lim_{t \to +\infty} \sigma(t) = 1$ and $\lim_{t \to -\infty} \sigma(t) = 0$).

Then for every integer $m \ge 1$ and every constant $C > C_f$ (and $C = C_f$ when the infimum in $C_f$ is attained), there exist parameters $c_0 \in \mathbb{R}$, $c_1, \dots, c_m \in \mathbb{R}$, $a_1, \dots, a_m \in \mathbb{R}^d$, and $b_1, \dots, b_m \in \mathbb{R}$ defining

$$
f_m(x) = c_0 + \sum_{k=1}^{m} c_k \sigma(\langle a_k, x \rangle + b_k)
$$

with $c_0 = f(0)$ and $\sum_{k=1}^{m} |c_k| \le 2 r C$ such that

$$
\int_{B_r} \bigl(f(x) - f_m(x)\bigr)^2 \, d\mu(x) \le \frac{(2 r C)^2}{m}.
$$

The proof expresses $f - f(0)$ in the $L^2(\mu)$-closure of the convex hull of signed half-space indicators of norm at most $2 r C$, applies Maurey's probabilistic empirical-average lemma in Hilbert space to obtain an $m$-term convex combination with squared error at most $(2 r C)^2 / m$, and approximates each step function in $L^2(\mu)$ by rescaled sigmoids $\sigma(\lambda(\langle a, x\rangle + b))$ as $\lambda \to \infty$, using half-spaces whose boundary hyperplane has $\mu$-measure zero (on the boundary itself a scaled sigmoid need not converge to the indicator).

## Depends on

- [Discriminatory and sigmoidal activation functions](discriminatory-function-and-cybenko-criterion.md)
- [Fourier Barron class and spectral first-moment norm](fourier-barron-class.md)

## Proof depends on

- [Discriminatory and sigmoidal activation functions](discriminatory-function-and-cybenko-criterion.md)
- [Fourier Barron class and spectral first-moment norm](fourier-barron-class.md)

## Background

- [Direct approximation theorem for the Barron space](../../supervised-learning/two-layer-neural-networks-and-barron-space/barron-direct-approximation.md): analogous $O(m^{-1/2})$ rate in the ReLU path-norm Barron space

## Sources

- A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*, IEEE Transactions on Information Theory 39(3) (1993), 930–945, Theorem 1 and Lemma 1 (Maurey–Jones–Barron Hilbert-space lemma). <https://doi.org/10.1109/18.256500>
