# Heat kernel of a flat two-torus as a lattice sum

Let $X=\mathbb R^2/\Gamma$, $\mu$, $\Lambda$ and $e_k$ be as in [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md). Let $\Delta$ be the Laplacian of $X$, the self-adjoint operator on $L^2(X,\mu)$ with domain $\{f:\sum_{k\in\Lambda}|k|^4|\hat f(k)|^2<\infty\}$ and $\Delta f=\sum_{k\in\Lambda}-|k|^2\hat f(k)e_k$, and let $e^{t\Delta}$, $t\ge0$, be its heat evolution. For every $t>0$:

1. the series $K_t(z)=\sum_{k\in\Lambda}e^{-t|k|^2}e^{ik\cdot z}$ converges absolutely and uniformly on $X$, and its sum $K_t$ is continuous, real valued and even;
2. for every $f\in L^2(X,\mu)$, $e^{t\Delta}f$ is the class of the continuous function $z\mapsto\int_XK_t(z-y)f(y)\,d\mu(y)$.

Fix $w\in X$ and put $u(t)=K_t(\cdot-w)$ for $t>0$. Then:

3. $\int_XK_t(z-w)\,d\mu(z)=1$, the zero Fourier mode; $u(t)$ lies in the domain of $\Delta$, $u(t+s)=e^{t\Delta}u(s)$ for $s>0$ and $t\ge0$, and $t\mapsto u(t)\in L^2(X,\mu)$ is continuously differentiable on $(0,\infty)$ with $u'(t)=\Delta u(t)$;
4. as $t\to0^+$, $u(t)$ tends to the unit point mass $\delta_w$ against every continuous $\varphi:X\to\mathbb C$ with $\sum_{k\in\Lambda}|\hat\varphi(k)|<\infty$, in particular every trigonometric polynomial: $\int_XK_t(z-w)\varphi(z)\,d\mu(z)\to\varphi(w)=\int_X\varphi\,d\delta_w$.

So $K_t$ is the heat kernel of $X$ relative to the probability Haar measure, with unit diffusivity, and the temperature at the receiver at time $t$ from a unit point impulse at displacement $w$ is $K_t(-w)=K_t(w)$.

## Depends on

- [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md)
- [Heat evolution for a nonpositive self-adjoint operator](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/spectral-heat-evolution.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Point mass on a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Completeness of the characters of a flat two-torus](completeness-of-the-characters-of-a-flat-two-torus.md): the expansion of $f$ and of $\varphi$, and the diagonal action $e^{t\Delta}e_k=e^{-t|k|^2}e_k$.
- [Positive definiteness of a Gram matrix and linear independence](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/positive-definiteness-of-a-gram-matrix-and-linear-independence.md): the Gram matrix of a basis of $\Lambda$ has a least eigenvalue $\lambda>0$, so $|k|^2\ge\lambda(n_1^2+n_2^2)$ for $k=n_1k_1+n_2k_2$.
- [Summable exp neg mul sq](../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md): $\sum_{k\in\Lambda}e^{-t|k|^2}\le\bigl(\sum_{n\in\mathbb Z}e^{-t\lambda n^2}\bigr)^2<\infty$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): for $K_t$ and for the series $\sum_k e^{-t|k|^2}\hat f(k)e_k$ and $\sum_k\hat\varphi(k)e_k$.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): $L^2(X,\mu)\subset L^1(X,\mu)$.
- [Parseval’s identity for a Hilbert basis](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): $|\hat f(k)|\le\|f\|_2$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrating the uniformly convergent series term by term, and the limit $t\to0^+$ in item 4.
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): $\mu$ charges every nonempty open set, so the continuous sum $\sum_k\hat\varphi(k)e_k$, equal to $\varphi$ almost everywhere, equals $\varphi$.
- [Integral against a point mass](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md): $\int\varphi\,d\delta_w=\varphi(w)$, applied to the real and imaginary, positive and negative parts.
- A diagonal operator with real nonpositive entries in an orthonormal basis is self-adjoint and nonpositive; continuity of a uniform limit of continuous functions; on a probability space uniform convergence implies $L^2$ convergence; $|k|^4e^{-2s|k|^2}\le Ce^{-s|k|^2}$ (plain text).

## Expansion

- Formalize the lattice-sum heat kernel of a flat two-torus.

## Sources

- The result is derived here.
