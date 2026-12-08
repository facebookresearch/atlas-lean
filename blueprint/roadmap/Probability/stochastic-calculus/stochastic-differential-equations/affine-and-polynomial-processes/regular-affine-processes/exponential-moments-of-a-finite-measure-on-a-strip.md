# Exponential moments of a finite measure are holomorphic on a strip

Let $N \ge 1$, let $\nu$ be a finite Borel measure on $\mathbb{R}^N$, and let

$$
V = \Bigl\{y \in \mathbb{R}^N : \int_{\mathbb{R}^N}e^{\langle y, x\rangle}\,\nu(dx) < \infty\Bigr\},\qquad h(z) = \int_{\mathbb{R}^N}e^{\langle z, x\rangle}\,\nu(dx)\quad (z \in \mathbb{C}^N,\ \mathrm{Re}\,z \in V),
$$

where $\langle z, x\rangle = \sum_k z_kx_k$; the integral defining $h$ converges absolutely because $|e^{\langle z, x\rangle}| = e^{\langle\mathrm{Re}\,z, x\rangle}$, and $h(iy)$, $y \in \mathbb{R}^N$, is the characteristic
function of $\nu$. Then $V$ is convex and contains $0$, and for every open set $V_0 \subseteq \mathbb{R}^N$ with $V_0 \subseteq V$, $h$ is holomorphic on the open strip
$S = \{z \in \mathbb{C}^N : \mathrm{Re}\,z \in V_0\}$: it has a complex Fréchet derivative at every point of $S$.

The source states that $h$ is analytic on $S$; for functions of several complex variables on an open set this is equivalent to holomorphy, an
equivalence not linked from this page.

## Depends on

None.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

$0 \in V$ because $\nu$ is finite. Convexity: for $a, b \in V$ and $s \in [0, 1]$, convexity of the exponential function gives
$e^{\langle sa + (1-s)b, x\rangle}$ $\le s\,e^{\langle a, x\rangle} + (1 - s)\,e^{\langle b, x\rangle}$, and integrating shows $sa + (1 - s)b \in V$. Holomorphy: fix $z_0 \in S$, put $y_0 = \mathrm{Re}\,z_0$, and choose $r > 0$
with $\{y : \max_k|y_k - y_{0,k}| \le 2r\} \subseteq V_0$; let $C$ be the set of its $2^N$ vertices $y_0 + 2r\varepsilon$, $\varepsilon \in \{-1, 1\}^N$, so that $C \subseteq V$. For $y$ in this box,
$\langle y, x\rangle \le \max_{c \in C}\langle c, x\rangle$, since a linear function on a box is largest at a vertex, so $e^{\langle y, x\rangle} \le \sum_{c \in C}e^{\langle c, x\rangle}$. On the neighbourhood
$O = \{z : \max_k|\mathrm{Re}\,z_k - y_{0,k}| < r\}$ of $z_0$, the map $z \mapsto e^{\langle z, x\rangle}$ has the complex derivative $w \mapsto \langle w, x\rangle e^{\langle z, x\rangle}$, of norm at most $\sum_k|x_k|\,e^{\langle\mathrm{Re}\,z, x\rangle}$ for the
maximum norm on $\mathbb{C}^N$. Since $r|t| \le e^{rt} + e^{-rt}$,

$$
|x_k|e^{\langle\mathrm{Re}\,z, x\rangle} \le r^{-1}\bigl(e^{\langle\mathrm{Re}\,z + re_k, x\rangle} + e^{\langle\mathrm{Re}\,z - re_k, x\rangle}\bigr),
$$

and $\mathrm{Re}\,z \pm re_k$ lies in the box, so the
derivative is bounded on $O$ by $b(x) = \frac{2N}{r}\sum_{c \in C}e^{\langle c, x\rangle}$, which is $\nu$-integrable; $e^{\langle z_0, x\rangle}$ is integrable by the same bound, and the integrands are continuous in $x$.
Differentiation under a dominated derivative, over $\mathbb{K} = \mathbb{C}$ with $H = \mathbb{C}^N$, gives the complex Fréchet derivative of $h$ at $z_0$. The source proves holomorphy in
each variable separately, by dominated convergence on two half-planes, and concludes with the Cauchy formula; the bound above gives the joint derivative directly.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Appendix, (A.1) and Lemma A.2. Read in the publisher's open-access copy (Project Euclid).
