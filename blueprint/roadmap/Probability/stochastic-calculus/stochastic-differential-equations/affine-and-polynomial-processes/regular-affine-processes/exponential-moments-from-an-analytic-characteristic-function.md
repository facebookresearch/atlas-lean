# Exponential moments of a finite measure from an analytic characteristic function

Let $N \ge 1$, let $\nu$ be a finite Borel measure on $\mathbb{R}^N$ with characteristic function $g(y) = \int e^{i\langle y, x\rangle}\,\nu(dx)$, and let $V$ and $h$ be as in
[exponential moments of a finite measure on a strip](exponential-moments-of-a-finite-measure-on-a-strip.md):

$$
V = \{y \in \mathbb{R}^N : \int e^{\langle y, x\rangle}\,\nu(dx) < \infty\}
$$

and
$h(z) = \int e^{\langle z, x\rangle}\,\nu(dx)$ for $\mathrm{Re}\,z \in V$. Let $W \subseteq \mathbb{C}^N$ be an open convex neighbourhood of $0$ and $G$ a holomorphic function on $W$ with
$g(y) = G(iy)$ for every $y \in \mathbb{R}^N$ with $iy \in W$. Then:

1. there is an open polydisc $P = \{z \in \mathbb{C}^N : |z_j| < \rho_j \text{ for all } j\}$, $\rho_j > 0$, contained in $W$, with $P \cap \mathbb{R}^N \subseteq V$ and $h = G$ on $P$;
2. $W \cap \mathbb{R}^N \subseteq V$, that is, $\int e^{\langle q, x\rangle}\,\nu(dx) < \infty$ for every $q \in W \cap \mathbb{R}^N$.

## Depends on

- [Exponential moments of a finite measure are holomorphic on a strip](exponential-moments-of-a-finite-measure-on-a-strip.md)

## Proof depends on

- [Moments of a finite measure from derivatives of its characteristic function](moments-from-derivatives-of-a-characteristic-function.md)
- [Exponential moments of a finite measure are holomorphic on a strip](exponential-moments-of-a-finite-measure-on-a-strip.md)

## Proof outline

The source proves item 1 as Lemma A.3 and item 2 as Lemma A.4. A proof must establish, as pages of their own or derived arguments:

- item 1: on a polydisc $P_{t\rho} \subseteq W$, $0 < t < 1$, the power series of $G(i\,\cdot)$ at $0$ converges absolutely, and its coefficients are

    $$
    c_{j_1 \dots j_N} = \frac{i^{j_1 + \dots + j_N}}{j_1!\cdots j_N!}\int x_1^{j_1}\cdots x_N^{j_N}\,\nu(dx)
    $$

    by the first linked result (all moments are finite, since $g$ is smooth near $0$); bounding odd moments by
    $x^{2k-1} \le (x^{2k} + x^{2k-2})/2$ makes $\sum|c_{j_1 \dots j_N}y_1^{j_1}\cdots y_N^{j_N}|$ finite on $P_{t\rho}$, which gives $\int e^{\langle q, x\rangle}\,\nu(dx) < \infty$ there by monotone convergence and
    $h = G$ by summing the series under the integral; this needs the Cauchy formula for power series of holomorphic functions of several variables, which is not linked from this page;

- item 2: for $a \in W \cap \mathbb{R}^N$, with $s_0 > 1$ such that $sa \in W$ for $s \in [0, s_0]$ and $\nu_a$ the image of $\nu$ under $x \mapsto \langle a, x\rangle$, the function
  $s \mapsto \int_{[0, \infty)}e^{st}\,\nu_a(dt)$ is finite and analytic near $0$ by item 1 and agrees with $s \mapsto G(sa) - \int_{(-\infty, 0)}e^{st}\,\nu_a(dt)$ there; the identity theorem for
  analytic functions of one real variable on an interval and monotone convergence then give finiteness up to $s_0$, so $a \in V$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Appendix, Lemmas A.3 and A.4 and their proofs, with the remark after Lemma A.4. Read in the publisher's open-access copy (Project Euclid).
