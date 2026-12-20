# Fourier completions for bounded disc temperatures

Let $g$ be a measurable real boundary temperature on the unit circle, $0\le g\le1$ almost everywhere, with normalized arclength $dm=d\theta/(2\pi)$. Write $c_k=\int g(e^{i\theta})e^{-ik\theta}\,dm$ and $p=c_0$. These are also the coefficients of the harmonic temperature inside the disc: its holomorphic completion with real value at zero is $F(z)=p+2\sum_{k\ge1}c_k z^k$. Given $p,c_1,\ldots,c_n$ ($n\ge0$), the following algorithm tests feasibility and returns **the entire closed disk of possible $c_{n+1}$**. Profiles are identified up to arclength-null sets.

If $p\notin[0,1]$ the data are impossible. For $p=0$ or $1$, only the constant profile $p$ is possible, so all positive-index coefficients must vanish. Otherwise let $h=e^{i\pi p}$ and set

$$\Psi(w)=\frac{e^{i\pi w}-h}{e^{i\pi w}-\bar h},\qquad B_0=\Psi(F),\qquad \gamma_j=B_j(0).$$

Here $\Psi$ maps the strip $0<\operatorname{Re}w<1$ bijectively onto the open unit disc, and $\Psi^{-1}$ denotes the inverse of this restriction: $\Psi^{-1}(b)=\frac{1}{i\pi}\log\frac{h-\bar hb}{1-b}$, with the logarithm taking imaginary part in $(0,\pi)$. Use Taylor series modulo the available order, so $B_0$ is known through degree $n$ and $\gamma_0=0$. While $j<n$ and $|\gamma_j|<1$, compute

$$B_{j+1}(z)=\frac{B_j(z)-\gamma_j}{z(1-\bar\gamma_j B_j(z))}.$$

An encountered $|\gamma_j|>1$ means infeasibility. At $|\gamma_j|=1$, $B_j$ must be the constant $\gamma_j$: reject if any of its available higher coefficients is nonzero. Otherwise the completion is unique: reverse the previous steps by $B_i=(\gamma_i+zB_{i+1})/(1+\bar\gamma_i zB_{i+1})$, and take $c_{n+1}=\tfrac12[z^{n+1}]\Psi^{-1}(B_0)$. The notation $[z^k]$ means Taylor coefficient, not derivative.

If $|\gamma_j|<1$ for every $0\le j\le n$, the center $C$ of the disk is obtained by starting with $B_{n+1}\equiv0$, reversing all steps from $i=n$ to zero, and taking $C=\tfrac12[z^{n+1}]\Psi^{-1}(B_0)$. Its radius is

$$R=\frac{\sin(\pi p)}{\pi}\prod_{j=1}^{n}(1-|\gamma_j|^2).$$

Each boundary coefficient of a **positive-radius disk** has a unique representing temperature. It is the indicator of exactly $n+1$ nonempty arcs separated by nonempty gaps. For earlier termination at $j$ the unique profile is the indicator of exactly $j$ such arcs. Conversely the mean and first $n$ positive-index coefficients of an indicator of at most $n$ arcs determine it among *all* $[0,1]$-valued profiles. Endpoints can be recovered by solving two polynomial equations from the reversed finite recursion. Here and below arcs are counted after merging adjacent pieces and discarding null sets.

**Stability at a nonconstant arc profile.** For $E$ consisting of $d$ separated nonempty arcs, $1\le d\le n$, put $\epsilon=\max_{0\le k\le n}|c_k(g)-c_k(\mathbf1_E)|$. For small $\epsilon$ one has $\|g-\mathbf1_E\|_{L^1(dm)}\le C_E\sqrt\epsilon$. For each such fixed $E$ and fixed $n$, no higher exponent works uniformly near $\mathbf1_E$ among all bounded temperatures, even at its exact mean.

## Depends on

- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md)

## Proof depends on

- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md)
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md)

## Expansion

A good expansion links these prerequisites:

- A square-summable two-sided sequence is the Fourier coefficient sequence of a square-integrable function on the circle (Riesz–Fischer).
- For $0<p<1$, $g\mapsto\Psi(F)$ is a bijection from the $[0,1]$-valued profiles of mean $p$, up to null sets, onto the holomorphic maps of the disc into itself vanishing at zero.
- One step of the Schur algorithm: for $|\gamma|<1$, $B\mapsto(B-\gamma)/(z(1-\bar\gamma B))$ is a bijection from the holomorphic self-maps of the disc with value $\gamma$ at zero onto all holomorphic maps of the disc into the closed disc, with inverse $U\mapsto(\gamma+zU)/(1+\bar\gamma zU)$.
- A rational function without poles on the closed disc and of modulus one on the circle is a finite Blaschke product, and composing a finite Blaschke product with a disc automorphism keeps its degree.
- On the circle, the argument of a finite Blaschke product of degree $d\ge 1$ increases strictly, by $2\pi d$ over one turn.
- The holomorphic completion of the indicator of finitely many arcs as an explicit finite product after exponentiation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.12)–(6.4.14), printed pp. 228–229, for the forward circle Fourier and disc Poisson formulas. The main result is derived here.
