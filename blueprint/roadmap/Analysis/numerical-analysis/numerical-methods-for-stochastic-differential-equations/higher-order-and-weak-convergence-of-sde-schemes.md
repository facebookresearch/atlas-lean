# Higher-order and weak convergence of SDE time-stepping schemes

This node is still to be broken down. It delimits the convergence results for SDE time-stepping schemes beyond the strong rate of Euler–Maruyama, for a scalar equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ on $[0, T]$ with step $\Delta$. It records what the opened sources state and where the hypotheses they defer to are found; it asserts no rate beyond those statements.

- **Weak order of Euler–Maruyama.** Owen states that the [Euler–Maruyama scheme](euler-maruyama-strong-convergence.md) has [weak order](strong-and-weak-order-of-convergence.md) $1$ for polynomial test functions when the drift and diffusion coefficients satisfy a linear growth bound and are four times continuously differentiable. He also notes that binary $\pm 1$ variables can replace the Gaussian $Z_k$, the difference being minor for large $N$ by the central limit theorem; the weak rate of that variant is treated in Kloeden and Platen, Chapter 14, not opened here.
- **Milstein scheme.** For an autonomous equation, the scheme

    $$\widehat X_{t_k} = \widehat X_{t_{k-1}} + a\,\Delta_k + b\,\sqrt{\Delta_k}\, Z_k + \tfrac12\, b\, b'\,(Z_k^2 - 1)\,\Delta_k,$$

    with $a$, $b$, $b'$ evaluated at $\widehat X_{t_{k-1}}$, $\Delta_k = t_k - t_{k-1}$ and independent $Z_k \sim N(0, 1)$, adds the leading Itô–Taylor term that Euler–Maruyama omits. The sources state that it attains strong order $1$ and weak order $1$; the sufficient conditions on the coefficients are those of Kloeden and Platen, Chapter 10.3, to which the sources defer.
- **Weak order two.** The scheme of Kloeden and Platen's Chapter 14.2, quoted as equation (6.24) of the first source, is a weak second-order scheme; Owen notes that it requires at least six continuous derivatives of the coefficients and extra smoothness of the test function. Sufficient conditions are in that chapter, not opened here.
- **Cost.** With weak order $\beta$, the mean square error of a Monte Carlo estimate of $\mathbb{E}\, f(X_T)$ at total cost $C$ decays like $C^{-2\beta/(2\beta+1)}$ when the number of paths grows like $N^{2\beta}$ for $N$ steps per path; Owen remarks that the higher strong rate of the Milstein scheme lowers the [multilevel Monte Carlo cost](multilevel-monte-carlo-complexity.md) from $O(\epsilon^{-2}(\log\epsilon)^2)$ to $O(\epsilon^{-2})$, which in that theorem's terms needs the variance of fine–coarse differences to be $O(h_\ell^2)$, a mean-square rather than $L^1$ strong-order property.

## Expansion

A good expansion gives each item its own statement page with precise hypotheses and test-function class: the weak order of Euler–Maruyama, the strong order of the Milstein scheme, its weak order, the weak order-two scheme, the bias–variance cost optimization as an elementary result, and mean-square versions of the strong orders, which the multilevel variance condition uses. The convergence theorems need a proof source with locators, such as Kloeden and Platen, *Numerical Solution of Stochastic Differential Equations* (Springer, 1999), Chapters 10, 13 and 14, which the sources below cite; the vector case of the Milstein scheme needs the iterated Itô integrals (Lévy areas) as well.

## Depends on

- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)
- [Strong convergence of the Euler–Maruyama scheme](euler-maruyama-strong-convergence.md)

## Proof depends on

- [Strong convergence of the Euler–Maruyama scheme](euler-maruyama-strong-convergence.md)

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 6, <https://artowen.su.domains/mc/Ch-processes.pdf>: §6.5, the weak order of Euler–Maruyama and its sufficient conditions, binary increments, the bias–variance trade-off and the rate $C^{-2\beta/(2\beta+1)}$, "Higher order schemes" with the Milstein scheme (6.23) and the weak second-order scheme (6.24), and the remark on Milstein within multilevel simulation.
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §5 (weak order $1$ of Euler–Maruyama, equation (5.5)) and §6 (Milstein's higher order method, strong order $1$).
