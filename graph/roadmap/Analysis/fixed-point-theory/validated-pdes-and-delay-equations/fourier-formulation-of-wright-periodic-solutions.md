# Fourier formulation of periodic solutions of Wright's equation

Periodic solutions of Wright's delay equation that stay above $-1$, the phase space the sources work in, correspond exactly to zero-mean Fourier coefficient sequences solving a countable system of quadratic equations, in which the delay becomes multiplication by $e^{-i\omega k}$; this is the zero-finding problem on which computer-assisted proofs about Wright's equation are built.

**Theorem (van den Berg–Jaquette, Theorem 2.2; Lessard, Section 2 and Lemma 3.2(b)).** Fix $\alpha > 0$ and consider Wright's equation $y'(t) = -\alpha \, y(t - 1)[1 + y(t)]$ on $\mathbb R$.

1. **Coefficients in $\ell^1$ (van den Berg–Jaquette, Theorem 2.2):** let $\omega > 0$ and let $\ell^1_{\mathrm{sym}}$ be the set of complex sequences $a = (a_k)_{k \in \mathbb Z}$ with $\sum_k |a_k| < \infty$, $a_0 = 0$ and $a_{-k} = \overline{a_k}$ for all $k$. For $a \in \ell^1_{\mathrm{sym}}$ put $y_a(t) := \sum_{k \in \mathbb Z} a_k e^{i \omega k t}$ and, for $k \ge 1$,

$$
G(\alpha, \omega, a)_k := \bigl( i \omega k + \alpha e^{-i \omega k} \bigr) a_k + \alpha \sum_{k_1 + k_2 = k} e^{-i \omega k_1} a_{k_1} a_{k_2},
$$

with the sum over all $k_1, k_2 \in \mathbb Z$. If $a \in \ell^1_{\mathrm{sym}}$ and $G(\alpha, \omega, a)_k = 0$ for every $k \ge 1$, then $y_a$ is a periodic solution of Wright's equation with period $2\pi/\omega$. Conversely, if $y$ is a periodic solution of Wright's equation with period $2\pi/\omega$ and $y(t) > -1$ for all $t \in \mathbb R$, then its Fourier coefficients $a_k := \frac{\omega}{2\pi} \int_0^{2\pi/\omega} y(t) e^{-i\omega k t} \, dt$ form a sequence in $\ell^1_{\mathrm{sym}}$ (in particular $y$ has mean zero) with $G(\alpha, \omega, a)_k = 0$ for every $k \ge 1$, and $y = y_a$.

2. **Weighted form with the frequency as unknown (Lessard, Lemma 3.2(b)):** let $s \ge 2$, and let $\Omega^s$ be the space of sequences $x = (x_k)_{k \ge 0}$ with $x_0 = (L, a_0) \in \mathbb R^2$ and $x_k = (a_k, b_k) \in \mathbb R^2$ for $k \ge 1$ such that $\|x\|_s := \sup_{k \ge 0} w_k \max(|x_{k,1}|, |x_{k,2}|) < \infty$, where $w_0 := 1$ and $w_k := k^s$ for $k \ge 1$. Put $c_0 := a_0$, $c_k := a_k + i b_k$ and $c_{-k} := \overline{c_k}$ for $k \ge 1$, let $y_x(t) := \sum_{k \in \mathbb Z} c_k e^{ikLt} = a_0 + 2 \sum_{k \ge 1} (a_k \cos kLt - b_k \sin kLt)$, and

$$
g_k(x) := \bigl( ikL + \alpha e^{-ikL} \bigr) c_k + \alpha \sum_{k_1 + k_2 = k} e^{-i k_1 L} c_{k_1} c_{k_2} \quad (k \ge 0), \qquad h(x) := a_0 + 2 \sum_{k \ge 1} a_k .
$$

For $x \in \Omega^s$ with $L > 0$: $h(x) = 0$ and $g_k(x) = 0$ for every $k \ge 0$ if and only if $y_x$ is a $(2\pi/L)$-periodic solution of Wright's equation with $y_x(0) = 0$.

## Depends on

None.

## Proof depends on

- [Fourier coefficients determine a continuous function](../../harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md)

## Remarks

The source's claims beyond the statement above. Van den Berg–Jaquette restrict attention to solutions with $y > -1$ (Section 1): a solution that reaches $-1$ is identically $-1$, and a solution below $-1$ decreases without bound, so the constant solution $y \equiv -1$, whose mean is $-1$, is the periodic solution the restriction leaves out. For a periodic solution above $-1$, integrating $\frac{d}{dt} \log(1 + y(t)) = -\alpha y(t - 1)$ over a period gives mean zero (Remark 2.1). Both proofs use that every periodic solution of Wright's equation is smooth (real analytic, by a result van den Berg–Jaquette quote as Lemma 1.6), so its Fourier coefficients decay faster than any power. In part 1 the trivial solution $y \equiv 0$ is the sequence $a = 0$, a periodic solution of every period. Lessard's zero-finding map collects $h$, the real part of $g_0$ (whose imaginary part vanishes identically) and the real and imaginary parts of $g_k$, $k \ge 1$. The condition $h = 0$, that is $y(0) = 0$, is a phase condition that places a zero of $y$ at $t = 0$; it does not remove all time translations, since a slowly oscillating periodic solution has two zeros in each minimal period. Van den Berg–Jaquette rescale $a$ by its dominant mode to study the Hopf bifurcation at $\alpha = \pi/2$ (Definition 2.3, Theorems 2.4 and 2.8).

## Sources

- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, J. Differential Equations 264(12) (2018), 7412–7462; locators as in the author copy [arXiv:1704.00029v1](https://arxiv.org/abs/1704.00029v1), dated March 31, 2017: Section 1, Eqs. (1.1)–(1.3) and Lemma 1.6; Section 2, Remark 2.1, Eqs. (2.1)–(2.4), Theorem 2.2, Definition 2.3 and Theorems 2.4 and 2.8.
- J.-P. Lessard, *Recent advances about the uniqueness of the slowly oscillating periodic solutions of Wright's equation*, J. Differential Equations 248(5) (2010), 992–1016; locators as in the undated [author copy](https://www.math.mcgill.ca/jplessard/papers/wright.pdf) read: Section 2, Eqs. (2)–(7); Section 3, Eqs. (8)–(9) and Lemma 3.2.
