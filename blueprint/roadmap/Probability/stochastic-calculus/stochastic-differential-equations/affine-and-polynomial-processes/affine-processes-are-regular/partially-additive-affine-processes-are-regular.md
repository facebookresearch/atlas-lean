# Partially additive affine processes are regular

Every [partially additive](partially-additive-affine-process.md), stochastically continuous [affine process](affine-process-kst.md) is
[regular](regularity-of-an-affine-process.md).

## Depends on

- [Partially additive affine process](partially-additive-affine-process.md)
- [Regularity of an affine process](regularity-of-an-affine-process.md)

## Proof depends on

- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)
- [Derivatives of the transform in the nonnegative components](derivatives-in-the-nonnegative-components.md)
- [The exponent maps the interior of the domain into itself](exponent-preserves-the-interior.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Additivity and positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

The source proves the theorem in three steps.

1. *Interior.* It embeds $\Phi$ and $\psi$ in the extended semi-flow $\Upsilon(t, u) = (\psi(t, u_{1..d}), \Phi(t, u_{1..d})u_{d+1})$ and shows by a
   Taylor expansion of the semi-flow equation that $F(u) = \partial_t\Phi(t, u)|_{t=0}$ and $R(u) = \partial_t\psi(t, u)|_{t=0}$ exist and are continuous
   for $u \in \mathcal U^\circ$, following in part Montgomery and Zippin, *Topological Transformation Groups*, Chapter V.5.2, and Dawson and Li,
   Ann. Probab. 34 (2006), Theorem 4.1. Since $\Phi$ is the last component of $\Upsilon$, this step covers $F$ and $R$ together.
2. *Continuous extension to $\mathcal U$.* It writes $\exp(F(u) + \langle x, R(u)\rangle)$ as a limit of characteristic functions of infinitely divisible
   sub-stochastic measures and, by Lévy's continuity theorem, Helly's selection theorem and the uniqueness of weak limits, as
   $\int e^{\langle u, \xi\rangle}\mu(x, d\xi)$ for $u \in \mathcal U^\circ$; dominated convergence then extends $F$ and $R$ continuously to $\mathcal U$.
3. *The derivatives on $\mathcal U$.* The formula $F(u) = \partial_t\Phi(t, u)|_{t=0}$ for $u \in \mathcal U$, and the identity $\psi(t, u) - u = \int_0^tR(\psi(s, u))\,ds$, are
   derived here. Fix $u \in \mathcal U$. Since $\mathcal Q$ is open in
   $\mathbb{R}_{\ge0} \times \mathcal U$ and contains $\{0\} \times \mathcal U$, there are $t > 0$ and $\delta > 0$ with $[0, t] \times \{w \in \mathcal U : |w - u| \le \delta\}$ $\subseteq \mathcal Q$
   (a compact segment in an open set has a uniform neighbourhood). Take $u_n \in \mathcal U^\circ$ with $|u_n - u| \le \delta$ and $u_n \to u$. For $s < t$ and
   small $h > 0$ the semi-flow equation gives $\Phi(s + h, u_n) - \Phi(s, u_n)$ $= \Phi(s, u_n)\bigl(\Phi(h, \psi(s, u_n)) - 1\bigr)$; as
   $\psi(s, u_n) \in \mathcal U^\circ$, step 1 shows that $s \mapsto \Phi(s, u_n)$ has the right derivative $\Phi(s, u_n)F(\psi(s, u_n))$ on $[0, t)$, which is
   continuous in $s$ because $\Phi$ and $\psi$ are jointly continuous on $\mathcal Q$ and $F$ is continuous on $\mathcal U^\circ$. A continuous function on $[0, t)$
   whose right derivative exists everywhere and is continuous is continuously differentiable, so
   $\Phi(t', u_n) - 1 = \int_0^{t'}\Phi(s, u_n)F(\psi(s, u_n))\,ds$ for $t' < t$. Let $n \to \infty$: the left side tends to $\Phi(t', u) - 1$ by joint continuity;
   the integrands tend to $\Phi(s, u)F(\psi(s, u))$, and they are bounded uniformly in $n$ and $s$, because $|\Phi| \le 1$ on $\mathcal Q$ and $F \circ \psi$ is
   continuous on the compact set $[0, t'] \times (\{u_n : n \in \mathbb N\} \cup \{u\})$, with $\psi$ mapping $\mathcal Q$ into $\mathcal U$ where $F$ is continuous. By dominated
   convergence (the linked theorem for $[0, \infty]$-valued functions, applied to $C + \mathrm{Re}$ and $C + \mathrm{Im}$ of the integrands with $C$ their
   bound, and combined by additivity), $\Phi(t', u) - 1 = \int_0^{t'}\Phi(s, u)F(\psi(s, u))\,ds$ for $t' < t$. The integrand is continuous in $s$, so $\Phi(\cdot, u)$ is
   differentiable at $0$ with derivative $\Phi(0, u)F(\psi(0, u)) = F(u)$. The same argument with $\psi$ in place of $\Phi$ gives the identity
   $\psi(t', u) - u = \int_0^{t'}R(\psi(s, u))\,ds$ and $R(u) = \partial_t\psi(t, u)|_{t=0}$.

The right-derivative lemma (a continuous function with a continuous right derivative is continuously differentiable), Lévy's continuity
theorem for finite measures, Helly's selection theorem for measures on $\mathbb{R}^d$ and the uniqueness of weak limits are not linked from
this page.

## Expansion

- Add planned pages for the right-derivative lemma, Lévy's continuity theorem for finite measures, Helly's selection theorem for measures on $\mathbb{R}^d$, and uniqueness of weak limits, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 4, Theorem 4.3 and its proof. Read in the publisher's free-to-read published version.
