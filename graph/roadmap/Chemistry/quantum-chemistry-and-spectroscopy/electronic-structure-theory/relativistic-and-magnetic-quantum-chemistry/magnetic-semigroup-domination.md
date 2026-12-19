# Diamagnetic Semigroup Domination

For a spinless magnetic Schrodinger operator, the heat semigroup is pointwise dominated by the nonmagnetic one acting on $|f|$, and therefore the ground-state energy can only increase when a magnetic field is switched on.

Let $n\ge 1$, $A\in L^2_{\mathrm{loc}}(\mathbb{R}^n;\mathbb{R}^n)$ and $V\in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ real with $V\ge 0$. Let $H(A)$ be the nonnegative self-adjoint operator on $L^2(\mathbb{R}^n)$ associated with the closure of the quadratic form

$$
q_A[f]=\int_{\mathbb{R}^n}\big|(-i\nabla-A)f\big|^2\,dx+\int_{\mathbb{R}^n}V|f|^2\,dx,\qquad f\in C_c^\infty(\mathbb{R}^n),
$$

and let $H(0)$ be the operator obtained with $A=0$; formally $H(A)=(-i\nabla-A)^2+V$.

**Theorem.** For every $f\in L^2(\mathbb{R}^n)$ and every $t\ge 0$,

$$
\big|e^{-tH(A)}f\big|\le e^{-tH(0)}|f|\qquad\text{almost everywhere on }\mathbb{R}^n .
$$

**Corollary.** $\inf\sigma\big(H(A)\big)\ge\inf\sigma\big(H(0)\big)$.

## Context

This comparison of semigroups is the operator form of diamagnetism: for spinless electrons a magnetic field never lowers the ground-state energy and never increases heat-kernel or Green-function bounds. It fails for the Pauli operator with spin, which is why spin-magnetic stability problems are subtle.

## Depends on

None.

## Proof depends on

- [Diamagnetic Inequality](diamagnetic-inequality.md)
- [Kato Distributional Inequality](kato-distributional-inequality.md)

## Expansion

Simon's abstract criterion states that for a positivity-preserving semigroup $e^{-tB}$ and a semigroup $e^{-tH}$, the domination $|e^{-tH}f|\le e^{-tB}|f|$ holds for all $f$ iff, for $f$ in the form domain of $H$, $|f|$ lies in the form domain of $B$ and $\operatorname{Re}\,h(f,g)\ge b(|f|,|g|)$ whenever $g=\operatorname{sgn}(f)\,|g|$; this is the form version of Kato's inequality. The diamagnetic inequality supplies $|f|\in H^1$ with $|\nabla|f||\le|(\nabla-iA)f|$, and the potential terms coincide on $|f|$, which verifies the criterion. The corollary follows from $\|e^{-tH}\|=e^{-t\inf\sigma(H)}$ and the domination of norms. Prerequisites are closability of the magnetic form with $L^2_{\mathrm{loc}}$ potentials and the density of $C_c^\infty$, the Beurling-Deny criteria for positivity-preserving semigroups, and Simon's characterization of semigroup domination via forms.

## Sources

- [B. Simon, Kato's inequality and the comparison of semigroups, J. Funct. Anal. 32 (1979) 97-101](https://doi.org/10.1016/0022-1236%2879%2990079-X)
