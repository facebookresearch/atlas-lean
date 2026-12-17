# Weighted Fourier convolution algebra and analyticity on strips

Bi-infinite sequences whose weighted sum $\sum_k |c_k| \nu^{|k|}$ is finite form a Banach algebra under discrete convolution, and the Fourier series built from such a sequence is bounded by its weighted norm on a complex strip whose half-width grows like $\log \nu$.

Fix a real weight $\nu \ge 1$.

**1. The space (Hungria–Lessard–Mireles James 2016, Eqs. (1.1)–(1.2) and Section 2.1).** The space $\ell^1_\nu$ consists of all complex sequences $c = (c_k)_{k \in \mathbb{Z}}$ with

$$
\|c\|_\nu := \sum_{k \in \mathbb{Z}} |c_k| \, \nu^{|k|} < \infty .
$$

With this norm $\ell^1_\nu$ is a Banach space; for $\nu = 1$ it is the Wiener algebra $\ell^1(\mathbb{Z})$, whose convolution and norm inequality are on the pages [Convolution of an $\ell^1$ sequence with an $\ell^p$ sequence](../../banach-spaces/sequence-spaces/convolution-on-p/l1-conv.md) and [Young's inequality with one $\ell^1$ factor](../../banach-spaces/sequence-spaces/convolution-on-p/norm-l1-conv-le.md) (case $p = 1$).

**2. Convolution and the algebra inequality (same source, Section 2.1).** For $a, b \in \ell^1_\nu$ the discrete convolution is the sequence

$$
(a * b)_n := \sum_{\substack{n_1 + n_2 = n \\ n_1, n_2 \in \mathbb{Z}}} a_{n_1} b_{n_2} \qquad (n \in \mathbb{Z}).
$$

Then $a * b \in \ell^1_\nu$ and $\|a * b\|_\nu \le \|a\|_\nu \|b\|_\nu$, so $(\ell^1_\nu, *)$ is a Banach algebra. The closed subspace of conjugate-symmetric sequences, those with $c_{-k} = \overline{c_k}$ for every $k \in \mathbb{Z}$ (the coefficient sequences of real-valued Fourier series), is closed under $*$ and is a real Banach subalgebra (same source, Section 4); it is not a complex subalgebra, since multiplying a conjugate-symmetric sequence by $i$ destroys the symmetry.

**3. Bound on a strip (Castelli–Lessard–Mireles James 2018, Section 1.1 and Remark 12, Eqs. (64)–(65)).** Let $\nu > 1$, let $L > 0$ be a period, and set

$$
r := \frac{L \log \nu}{2\pi}, \qquad A_r := \{ w \in \mathbb{C} : |\operatorname{Im} w| < r \}.
$$

For $c \in \ell^1_\nu$ the series $f(w) := \sum_{k \in \mathbb{Z}} c_k \, e^{2\pi i k w / L}$ converges absolutely and uniformly on $A_r$, because $|e^{2\pi i k w / L}| \le \nu^{|k|}$ for every $w \in A_r$ and $k \in \mathbb{Z}$, and

$$
\sup_{w \in A_r} |f(w)| \le \|c\|_\nu .
$$

The function $f$ is $L$-periodic and analytic on the strip $A_r$; elements of $\ell^1_\nu$ with $\nu > 1$ are thus the Fourier coefficient sequences of periodic functions analytic on a strip about the real axis (Hungria–Lessard–Mireles James 2016, Section 1). With $L = 2T$ the half-width is $r = T \log(\nu) / \pi$, which is the form used by Castelli, Lessard and Mireles James.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 1, Eqs. (1.1)–(1.2), Section 2.1, and Section 4 (the conjugate-symmetric subspace), [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
- R. Castelli, J.-P. Lessard, and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (II): a posteriori analysis and computer assisted error bounds*, J. Dynam. Differential Equations 30 (2018), 1525–1581, Section 1.1 (the strip $A_r$) and Section 3.2, Remark 12, Eqs. (64)–(65), [DOI:10.1007/s10884-017-9609-z](https://doi.org/10.1007/s10884-017-9609-z).
