# Fourier Barron class and spectral first-moment norm

The Fourier Barron class $\Gamma_C$ on a Euclidean ball consists of functions admitting a Fourier representation whose first frequency moment $\int \|\omega\|_2 |\tilde{f}(\omega)|\, d\omega$ is at most $C$.

Let $d \ge 1$ be an integer, let $r > 0$, and let $B_r = \{x \in \mathbb{R}^d : \|x\|_2 \le r\}$ be the closed Euclidean ball of radius $r$ centered at the origin.

A real-valued function $f : B_r \to \mathbb{R}$ admits a **Fourier representation** on $B_r$ if there exists a complex-valued Borel measure $\tilde{F}$ on $\mathbb{R}^d$ such that

$$
f(x) = f(0) + \int_{\mathbb{R}^d} \bigl(e^{i \langle \omega, x \rangle} - 1\bigr) \, d\tilde{F}(\omega) \qquad \text{for all } x \in B_r.
$$

For such a representation, the **first-moment spectral quantity** is

$$
C(\tilde{F}) = \int_{\mathbb{R}^d} \|\omega\|_2 \, d|\tilde{F}|(\omega) \in [0, \infty],
$$

where $|\tilde{F}|$ is the total-variation measure of $\tilde{F}$. The **Fourier Barron constant** of $f$ on $B_r$ is the infimum $C_{f, B_r} = \inf C(\tilde{F})$ over all Fourier representations of $f$ on $B_r$ (set to $+\infty$ if none exists). For $C > 0$, the **Fourier Barron class** is

$$
\Gamma_{C, B_r} = \{ f : B_r \to \mathbb{R} \mid C_{f, B_r} \le C \}.
$$

When $f$ is defined on $\mathbb{R}^d$ with integrable Fourier transform $\hat{f}$ and $f$ agrees at every point of $B_r$ with its inverse Fourier integral $x \mapsto \int e^{i\langle \omega, x \rangle} \hat{f}(\omega)\, d\omega$ (for instance, $f$ is the continuous representative), taking $d\tilde{F}(\omega) = \hat{f}(\omega)\, d\omega$ gives

$$
C_{f, B_r} \le \int_{\mathbb{R}^d} \|\omega\|_2 |\hat{f}(\omega)| \, d\omega.
$$

## Depends on

None.

## Proof depends on

None.

## Background

- [Barron norm](../../supervised-learning/two-layer-neural-networks-and-barron-space/barron-norm.md): integral-representation Barron norm for ReLU networks on the unit cube

## Sources

- A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*, IEEE Transactions on Information Theory 39(3) (1993), 930–945, Sections II and III (definition of $C_f$ and $\Gamma_C$). <https://doi.org/10.1109/18.256500>
