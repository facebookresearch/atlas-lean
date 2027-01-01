# First variation of the Kohn–Sham energy

Fix finitely many nuclei at distinct $R_A\in\mathbb R^3$ with positive integer charges $Z_A$ and potential $v(r)=-\sum_A Z_A/|r-R_A|$. Take $N\ge 1$ orthonormal admissible spin-orbitals $\varphi_1,\ldots,\varphi_N$. Each spin component has real and imaginary parts in $H^1(\mathbb R^3)$. Inner products are conjugate-linear in the first argument. The $L^2$ inner products and norms of orbitals sum over both spins and, for weak gradients, the three spatial coordinates.

Choose $1\le i\le N$ and an admissible $\chi$ orthogonal to every occupied orbital. Write $c(r)=\sum_s\overline{\chi(r,s)}\,\varphi_i(r,s)$. Using fixed measurable representatives, keep the other orbitals unchanged and set, for real $t$,

$$
\varphi_i(t)=\frac{\varphi_i+t\chi}{\sqrt{1+t^2\|\chi\|_2^2}},\qquad
\rho_t(r)=\sum_{j=1}^N\sum_s |\varphi_j(t)(r,s)|^2.
$$

Write $W_t(r)=\int_{\mathbb R^3}\rho_t(y)/|r-y|\,dy$. With all density integrals over $\mathbb R^3$, let

$$
T(t)=\tfrac12\sum_j\|\nabla\varphi_j(t)\|_2^2,\qquad
V(t)=\int v\rho_t,\qquad J(t)=\tfrac12\int W_t\rho_t.
$$

For every $t$ the varied orbitals are orthonormal, $W_t$ is bounded on $\mathbb R^3$ and the three energy integrals converge absolutely. The derivative of $\rho_t$ at zero is $\dot\rho_0=2\operatorname{Re}c$ pointwise almost everywhere, in $L^1$ and in $L^3$. The three energy derivatives are

$$
\begin{aligned}
T'(0)&=\operatorname{Re}\langle\nabla\chi,\nabla\varphi_i\rangle,\\
V'(0)&=2\operatorname{Re}\int v c,\\
J'(0)&=2\operatorname{Re}\int W_0 c.
\end{aligned}
$$

Let $E_{\mathrm{xc}}$ be a real functional defined on the densities of this path near zero. Suppose $X(t)=E_{\mathrm{xc}}[\rho_t]$ is differentiable at zero with $X'(0)=\int v_{\mathrm{xc}}\dot\rho_0$ for a real measurable potential satisfying $\int |v_{\mathrm{xc}}|\sum_s(|\varphi_i|^2+|\chi|^2)<\infty$. Then

$$
\begin{aligned}
X'(0)&=2\operatorname{Re}\int v_{\mathrm{xc}}c,\\
(T+V+J+X)'(0)&=2\operatorname{Re}\left(\tfrac12\langle\nabla\chi,\nabla\varphi_i\rangle+\int(v+W_0+v_{\mathrm{xc}})c\right).
\end{aligned}
$$

## Depends on

- [Electronic energy form](../molecular-hamiltonian-and-born-oppenheimer/electronic-energy-form.md) for the nuclei, admissible spin-orbitals and weak gradients.
- [Coulomb and exchange integrals](../hartree-fock-theory/coulomb-and-exchange-integrals.md) for the direct Coulomb potential.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) with real parameter.

## Proof depends on

- [$H^1$ on the whole space](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on-univ-iff.md)
- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md) with $n=3$ and $p=2$.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md) with exponents $3$ and $3/2$.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the gradient pairing.
- [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) for the absolute Coulomb integrals.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) for symmetry of the Coulomb pairing.

## Expansion

Separate the uniform Coulomb potential bound for $L^1\cap L^3$ densities from the differentiation of the normalized density path and its energy terms.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory* (Springer, 2023), [arXiv:1912.10424v4](https://arxiv.org/abs/1912.10424v4), notation on pp. 2–3 and §2.4, pp. 10–11, display before (19) and (21), for the spin sum, orbital density and energy conventions. The finiteness and first variation statements under the stated pathwise hypothesis are derived here.
- [Mathlib, `MeasureTheory.integrableOn_ball_of_norm_le_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean#L104-L113) for local integrability of $|r|^{-3/2}$ in three dimensions.
