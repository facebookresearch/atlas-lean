# Higher-order and weak convergence of SDE time-stepping schemes

This node is still to be broken down. It covers weak convergence and the Milstein correction for a scalar equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ on $[0, T]$ with step $\Delta$. Coefficient assumptions and the test-function class are part of each convergence theorem, not consequences of the scheme's formula alone.

- **Weak order of Euler–Maruyama.** The [Euler–Maruyama scheme](euler-maruyama-scheme.md) attains [weak order](strong-and-weak-order-of-convergence.md) $1$ under additional smoothness and growth conditions on the coefficients and test functions. Kloeden and Platen, §14.1, identify four continuous derivatives of the coefficients among the assumptions of their Theorem 14.5.1; this is not a claim that four derivatives alone suffice. Larsson's Theorem 7 proves a version with exact deterministic initial values and coefficients and test function sufficiently smooth and decaying sufficiently fast at infinity. An expansion must state the complete hypotheses of the version it proves.
- **Two-point increments.** For weak approximation, independent increments taking the values $\pm\sqrt{\Delta}$ with equal probabilities can replace the Gaussian increments while maintaining weak order $1$ under the corresponding coefficient and test-function conditions (Higham, §5; Kloeden and Platen, §14.1). This approximates expectations rather than a prescribed Brownian path.
- **Milstein scheme.** For an autonomous equation and $\widehat X_0 = X_0$, the scheme is

    $$\widehat X_{t_k} = \widehat X_{t_{k-1}} + a\,\Delta_k + b\,\sqrt{\Delta_k}\, Z_k + \tfrac12\, b\, b'\,(Z_k^2 - 1)\,\Delta_k,$$

    with $a$, $b$, $b'$ evaluated at $\widehat X_{t_{k-1}}$, $\Delta_k = t_k - t_{k-1}$ and $Z_k = (B_{t_k}-B_{t_{k-1}})/\sqrt{\Delta_k}$. It adds the leading Itô–Taylor correction omitted by Euler–Maruyama. Higham, §6, and Larsson, §2.4, state its strong order $1$; Giles, §5.2, points to Kloeden and Platen's Theorem 10.3.5 for sufficient coefficient conditions. The rate theorem and its hypotheses are a separate part of the expansion from the scheme's definition.
- **Multilevel cost.** For Lipschitz payoffs of scalar SDEs under the mean-square convergence conditions used by Giles, §5.2, Milstein gives fine–coarse difference variance $O(h_\ell^2)$. This is $\beta = 2$ in the [multilevel complexity theorem](multilevel-monte-carlo-complexity.md), yielding cost $O(\epsilon^{-2})$ for root mean square error $\epsilon$, instead of Euler–Maruyama's $O(\epsilon^{-2}(\log\epsilon)^2)$ under its corresponding conditions. The variance argument uses the mean-square form of strong convergence.

## Expansion

The scalar Milstein definition is separate from both its Itô–Taylor derivation and its convergence analysis. The derivation in Larsson §2.4 and a Milstein strong-order-one theorem with complete coefficient and initial-value hypotheses remain separate proof obligations. The strong convergence theorem must distinguish an $L^1$ error bound from an $L^2$ error bound: the multilevel variance lemma assumes the latter and does not prove it. The existing multilevel complexity theorem gives the cost bound when the requisite bias, variance, and sampling-cost rates hold.

State and prove weak order one for Gaussian-increment Euler–Maruyama and for the variant with independent equiprobable increments $\pm\sqrt{\Delta}$. Each weak theorem must specify its full coefficient regularity and growth conditions, initial-value hypotheses, and test-function class. For the Gaussian case, Larsson §2.2 gives the proof route through the Kolmogorov backward equation and Itô's formula, with exact deterministic initial data and smoothness and decay conditions that must be stated precisely. The two-point case requires its own justification for approximation of expectations, not a pathwise error bound. Before adopting the more general hypotheses of Kloeden and Platen, check the full statements of Theorem 10.3.5 for Milstein strong convergence and Theorem 14.5.1 for weak Euler convergence.

## Depends on


- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)
- [Euler–Maruyama scheme and its continuous interpolation](euler-maruyama-scheme.md)
- [Strong error bound for the Euler–Maruyama scheme](euler-maruyama-strong-error-bound.md)
- [Complexity of multilevel Monte Carlo](multilevel-monte-carlo-complexity.md), for the multilevel variance exponent and cost bound.
- [Scalar Milstein scheme](scalar-milstein-scheme.md)

## Proof depends on


- [Strong error bound for the Euler–Maruyama scheme](euler-maruyama-strong-error-bound.md)
- [Fine–coarse variance for Milstein with a Lipschitz terminal payoff](milstein-lipschitz-payoff-variance.md)

## Sources

- P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*, Springer, Berlin, 1992, doi:10.1007/978-3-662-12616-5: §14.1, pp. 457–458, the Euler scheme's weak order $1$ under smoothness and growth conditions, four continuous derivatives among the assumptions, and the simplified weak Euler scheme with two-point increments. The locators here are in the publisher's chapter preview, not the full Theorem 14.5.1.
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §5, weak convergence (5.5) and the two-point variant (p. 538); §6, Milstein's method (6.1) and strong order $1$.
- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §2.2, Theorem 7 and its weak-convergence proof; §2.4, the Itô–Taylor derivation of Milstein's method and its strong-order statement.
- M. B. Giles, Multilevel Monte Carlo methods, *Acta Numerica* 24 (2015), 259–328, author copy <https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf>: §2.1, Theorem 1, and §§5.1–5.2, the Euler–Maruyama and Milstein mean-square, multilevel-variance and cost rates for Lipschitz payoffs.
