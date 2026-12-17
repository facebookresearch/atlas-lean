# Validated Floquet normal forms via radii polynomials

For a linear system $\dot{y} = A(t)y$ with $\tau$-periodic coefficients, the real Floquet normal form $\Phi(t) = Q(t)e^{Rt}$ of the principal fundamental matrix, with $R$ constant and real and $Q$ real and $2\tau$-periodic, is the solution of the periodic boundary value problem $\dot{Q} = A(t)Q - QR$, $Q(0) = I_n$. Solving for $R$ and the Fourier coefficients of $Q$ simultaneously in a space of algebraically decaying sequences, negativity of finitely many radii polynomials encloses the exact pair $(R, Q)$ without any rigorous integration of the flow.

**Setting.** Let $n \ge 1$, $\tau > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $\tau$-periodic, with expansion $A(t) = \sum_{k \in \mathbb{Z}} A_k e^{ik\pi t/\tau}$ in the $2\tau$-periodic basis, where $A_k$ is the [Fourier coefficient](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md) of $A$ with respect to period $2\tau$, $A_k = A_{k,1} + iA_{k,2}$ with $A_{k,1}, A_{k,2} \in \mathbb{R}^{n \times n}$ (so $A_k = 0$ for odd $k$). For an $n \times n$ matrix $C$ let $|C|_\infty = \max_{i,j} |c_{ij}|$. Put $w_0 = 1$, $w_k = k$ for $k \ge 1$, and for $s \ge 1$ let $\Omega^s$ be the Banach space of sequences $x = (x_0, x_1, x_2, \dots)$ with zeroth block $x_0 = (R, Q_0) \in (\mathbb{R}^{n \times n})^2$ and blocks $x_k = Q_k = (Q_{k,1}, Q_{k,2}) \in (\mathbb{R}^{n \times n})^2$ for $k \ge 1$, normed by

$$
\|x\|_s := \max\Bigl\{|R|_\infty,\ |Q_0|_\infty,\ \sup_{k \ge 1} \max\bigl(|Q_{k,1}|_\infty, |Q_{k,2}|_\infty\bigr)\, w_k^s\Bigr\},
$$

and assume $\|A\|_{s^*} := \sup_{k \ge 0} |A_k|_\infty w_k^{s^*} < \infty$ for some $s^* \ge 2$. Such an $x$ stands for the pair $(R, Q)$ with $Q(t) = Q_0 + \sum_{k \ne 0} (Q_{k,1} + iQ_{k,2}) e^{ik\pi t/\tau}$, where $Q_{-k,1} = Q_{k,1}$ and $Q_{-k,2} = -Q_{k,2}$, so that $Q(t)$ is real. Let $f(x) = (f(x)_0, f(x)_1, f(x)_2, \dots)$, with zeroth block $f(x)_0 := (f_\star, f_0)$ and blocks $f(x)_k := f_k$ for $k \ge 1$, be the Fourier form of $\dot{Q} = A(t)Q - QR$, $Q(0) = I_n$; the component $f_\star = 0$ is the initial condition $Q(0) = I_n$:

$$
f_\star := Q_0 + 2\sum_{k \ge 1} Q_{k,1} - I_n, \qquad f_0 := Q_0 R - (A * Q)_0, \qquad f_k := \begin{pmatrix} -\frac{k\pi}{\tau} Q_{k,2} + Q_{k,1}R - (A * Q)_{k,1} \\ \frac{k\pi}{\tau} Q_{k,1} + Q_{k,2}R - (A * Q)_{k,2} \end{pmatrix} \quad (k \ge 1),
$$

where $(A * Q)_{k,1}$ and $(A * Q)_{k,2}$ are the real and imaginary parts of $\sum_{k_1 + k_2 = k} A_{k_1} (Q_{k_2,1} + iQ_{k_2,2})$. Then $f$ maps $\Omega^s$ into $\Omega^{s-1}$ for $2 \le s \le s^*$ (Lemma 2.1).

**Theorem (Castelli–Lessard, Theorems 2.5 and 2.6).** Fix $2 \le s \le s^*$, an approximate zero $\bar{x} \in \Omega^s$ with finitely many nonzero components, and an injective bounded linear operator $J : \Omega^{s-1} \to \Omega^s$, so that $T(x) := x - Jf(x)$ maps $\Omega^s$ into itself. Let $B(r, s)$ be the closed ball of radius $r$ about $0$ in $\Omega^s$ and $B_{\bar{x}}(r, s) := \bar{x} + B(r, s)$. Suppose $Y = (Y_k)_{k \ge 0}$ and $Z(r) = (Z_k(r))_{k \ge 0}$ are sequences of entrywise nonnegative matrices (of the shapes of the components of $x$) with

$$
\bigl|(T(\bar{x}) - \bar{x})_k\bigr| \le Y_k, \qquad \sup_{b_1, b_2 \in B(r, s)} \bigl|\bigl(DT(\bar{x} + b_1)b_2\bigr)_k\bigr| \le Z_k(r) \qquad (k \ge 0),
$$

entrywise, where $|\cdot|$ takes absolute values entry by entry.

1. If $\|Y + Z(r)\|_s < r$, then $T$ maps $B_{\bar{x}}(r, s)$ into itself and is a contraction there, and $f$ has exactly one zero $x^* = (R^*, Q^*_0, Q^*_1, \dots)$ in $B_{\bar{x}}(r, s)$.
2. Let $M \ge 1$ and suppose that for $k \ge M$ the bounds have the form $Y_k = (M/k)^s Y_M (\mathbf{1}_n, \mathbf{1}_n)$ and $Z_k(r) = (M/k)^s Z_M(r) (\mathbf{1}_n, \mathbf{1}_n)$ for numbers $Y_M, Z_M(r) \ge 0$, where $\mathbf{1}_n$ is the $n \times n$ matrix of ones. With the radii polynomials $p_k(r) := Y_k + Z_k(r) - \frac{r}{w_k^s}(\mathbf{1}_n, \mathbf{1}_n)$ for $0 \le k < M$ and $p_M(r) := Y_M + Z_M(r) - \frac{r}{w_M^s}$, if all entries of $p_0(r), \dots, p_{M-1}(r)$ are negative and $p_M(r) < 0$, then $f$ has exactly one zero in $B_{\bar{x}}(r, s)$.

The uniqueness is local, in the certified ball: real Floquet factorizations $\Phi(t) = Q(t)e^{Rt}$ with $Q$ real and $2\tau$-periodic need not be unique (any such $R$ has the form $R = (2\tau)^{-1} L$ for a real logarithm $L$ of $\Phi(2\tau)$, with $Q(t) = \Phi(t)e^{-Rt}$, and different real logarithms can give different factorizations), so other zeros of $f$ may lie outside $B_{\bar{x}}(r, s)$.

The zero $x^*$ gives the real Floquet normal form $\Phi(t) = Q^*(t)e^{R^* t}$ of the principal fundamental matrix solution of $\dot{y} = A(t)y$, with $|R^* - \bar{R}|_\infty \le r$ and, for $k \ge 1$, the real parts $Q^*_{k,1}$ and the imaginary parts $Q^*_{k,2}$ of the Fourier coefficients of $Q^*$ each within $r w_k^{-s}$ of those of the approximation, entry by entry (so each complex entry is within $\sqrt{2}\, r w_k^{-s}$), and $|Q^*_0 - \bar{Q}_0|_\infty \le r$. Conversely, a real constant $R$ and a real $2\tau$-periodic $C^1$ function $Q$ with $\dot{Q} = A(t)Q - QR$ and $Q(0) = I_n$ give the principal fundamental matrix $\Phi(t) = Q(t)e^{Rt}$.

## Depends on

- [Real Floquet factorization with twice the period](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/real-floquet-factorization-with-twice-the-period.md)
- [Fourier coefficient on the additive circle](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Floquet's theorem](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-s-theorem.md)

## Sources

- R. Castelli and J.-P. Lessard, *Rigorous numerics in Floquet theory: computing stable and unstable bundles of periodic orbits*, SIAM J. Appl. Dyn. Syst. 12(1) (2013), 204–245, Section 1, Theorem 1.1 and (3); Section 2.1, (4)–(9) and Lemma 2.1; Section 2.3, (22), Theorem 2.5, (24)–(26), Definition 1 and Theorem 2.6, [DOI:10.1137/120873960](https://doi.org/10.1137/120873960). Numbering follows the authors' version of the article.
