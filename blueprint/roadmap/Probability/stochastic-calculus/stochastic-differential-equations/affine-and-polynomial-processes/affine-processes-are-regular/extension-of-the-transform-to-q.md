# Extension of the transform of an affine process

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md) with functions $\Phi$ and $\psi$. Then the set

$$
\mathcal Q = \bigl\{(t, u) \in \mathbb{R}_{\ge0} \times \mathcal U : \mathbb E^0[f_u(X_t)] \ne 0\bigr\}
$$

is open in $\mathbb{R}_{\ge0} \times \mathcal U$, the functions $\Phi$ and $\psi$ have a unique continuous extension to $\mathcal Q$ such that
$\mathbb E^x[f_u(X_t)] = \Phi(t, u)\exp\langle x, \psi(t, u)\rangle$ for all $x \in D$ and $(t, u) \in \mathcal Q$, and $\mathbb E^x[f_u(X_t)] = 0$ for all $x \in D$
whenever $(t, u) \in (\mathbb{R}_{\ge0} \times \mathcal U) \setminus \mathcal Q$.

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)

## Proof depends on

- [Bounded convergence theorem](../../../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Product identity for the transform of an affine process on the closed half-space](product-identity-of-the-transform-on-the-closed-half-space.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Additivity and positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

The source shows that $(t, u) \mapsto \mathbb E^x[f_u(X_t)]$ is continuous by stochastic continuity and dominated convergence (here the bounded convergence theorem: $|f_u| \le 1$ on $D$ for $u \in \mathcal U$, and the integrands converge in probability), extends the
identity $g(t, u, x)g(t, u, \xi) = g(t, u, x+\xi)g(t, u, 0)$ from $i\mathbb{R}^d$ to $\mathcal U$ (the linked
product identity, proved there one coordinate at a time by the maximum modulus principle on half-discs, where the source uses analyticity on $\mathcal U^\circ$ and the Schwarz reflection principle),
and obtains $\psi$ from the measurable solutions of Cauchy's functional equation (Aczél, *Functional Equations and their Applications*, 1966,
Section 2.2). The Aczél result is not linked from this page.

Continuity of the extension of $\psi$ is derived here. Write
$g(t, u, x) = \mathbb E^x[f_u(X_t)]$, continuous in $(t, u)$ for each $x$. On $\mathcal Q$, $e^{\langle x, \psi(t, u)\rangle} = g(t, u, x)/g(t, u, 0)$ is therefore
continuous in $(t, u)$ for each $x \in D$, and it is bounded in $x$ because $|g| \le 1$; boundedness on $D$ forces $\mathrm{Re}\,\psi_I \le 0$ and
$\mathrm{Re}\,\psi_J = 0$. Fix a coordinate $k$ and $(t_n, u_n) \to (t, u)$ in $\mathcal Q$, and put $w_n = \psi_k(t_n, u_n)$, $w = \psi_k(t, u)$. Taking $x = se_k \in D$
gives $e^{sw_n} \to e^{sw}$ for every $s \in [0, 1]$, with $|e^{sw_n}| \le 1$. From $s = 1$, $\mathrm{Re}\,w_n \to \mathrm{Re}\,w$ and the distance from $w_n - w$ to
$2\pi i\mathbb Z$ tends to $0$. If $w_n \not\to w$, a subsequence has either $w_n - w \to 2\pi i\ell$ with $\ell \ne 0$, which contradicts the convergence at
$s = 1/(2|\ell|)$, where the limits differ by the factor $-1$; or $|\mathrm{Im}(w_n - w)| \to \infty$. In the second case $e^{is a_n} \to 1$ for every $s \in [0, 1]$, with
$a_n = \mathrm{Im}(w_n - w)$, so dominated convergence on $[0, 1]$ (the linked theorem for $[0, \infty]$-valued functions, applied to $1 + \cos$ and $1 + \sin$
of $sa_n$ and combined by additivity) gives $\int_0^1 e^{isa_n}\,ds \to 1$, while $\int_0^1 e^{isa_n}\,ds = (e^{ia_n} - 1)/(ia_n) \to 0$. Hence $w_n \to w$, and
$\psi$ is continuous; $\Phi = g(\cdot, \cdot, 0)$ is continuous directly.

## Proof outline

The source obtains $\psi$ on $\mathcal Q$ from $h(x) = \Phi(t, u)^{-1}g(t, u, x)$, which is measurable with $h(x)h(\xi) = h(x + \xi)$ for $x, \xi \in D$, by a result on
measurable solutions of Cauchy's equation (Aczél, *Functional Equations and their Applications*, 1966, Section 2.2). A proof must establish, as
pages of their own:

- that a Borel measurable $G : D \to \mathbb{C}$ with $G(x + \xi) = G(x)G(\xi)$ for all $x, \xi \in D$ that vanishes nowhere on $D$ is of the form $G(x) = e^{\langle x, w\rangle}$ for
  some $w \in \mathbb{C}^d$: extend $G$ to $\mathbb{R}^d$ by $G(x - y) = G(x)/G(y)$, a measurable homomorphism into $\mathbb{C}^\times$, which is continuous and hence exponential;
- that $h$ vanishes nowhere on $D$ for $(t, u) \in \mathcal Q$. Nonvanishing on all of $D$ is needed in the first item: a zero of $h$ at $x_0$ forces $h = 0$ only on $x_0 + D$, and
  for $m \ge 1$, the Borel function equal to $1$ where $x_I = 0$ and to $0$ elsewhere is multiplicative on $D$, equals $1$ at $0$ and is not exponential.

The existing page on additive functionals measurable along curves credits a
wanted declaration and does not supply either step.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 2, Lemma 2.5 and its proof; from here on Φ and ψ denote these extensions. Read in the publisher's free-to-read published version.
