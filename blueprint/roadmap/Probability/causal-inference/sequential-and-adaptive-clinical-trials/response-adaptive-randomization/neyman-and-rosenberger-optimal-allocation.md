# Neyman and Rosenberger optimal binary-trial allocations

For comparing two binary arms via the Wald difference-in-proportions variance, Neyman allocation minimizes test variance for fixed total sample size, whereas Rosenberger's allocation minimizes expected total treatment failures at fixed statistical power and always assigns more patients to the superior arm.

**Theorem (Neyman and Rosenberger optimal allocations).** Fix two binary treatment arms with success probabilities $p_A, p_B \in (0, 1)$ and failure probabilities $q_A = 1 - p_A$, $q_B = 1 - p_B$. For an allocation proportion $\rho \in (0, 1)$ assigned to arm $A$ out of $n$ subjects, let

$$V(\rho) = \frac{p_A q_A}{\rho} + \frac{p_B q_B}{1 - \rho}$$

be the scaled asymptotic variance of $\hat{p}_A - \hat{p}_B$, and let $F(\rho) = (\rho q_A + (1 - \rho) q_B)\,V(\rho)$ be the scaled expected number of treatment failures required to achieve a fixed variance bound $V(\rho) / n = v_0 > 0$ (since $n = V(\rho)/v_0$).

**1. (Neyman allocation.)** On $(0, 1)$, $V(\rho)$ is strictly convex and uniquely minimized at

$$\rho_N = \frac{\sqrt{p_A q_A}}{\sqrt{p_A q_A} + \sqrt{p_B q_B}}.$$

**2. (Rosenberger optimal allocation.)** On $(0, 1)$, $F(\rho)$ attains a unique global minimum at

$$\rho_R = \frac{\sqrt{p_A}}{\sqrt{p_A} + \sqrt{p_B}},$$

which satisfies $\rho_R > 1/2$ if and only if $p_A > p_B$.

**Proof sketch.** Differentiating $V(\rho)$ gives $V'(\rho) = -p_A q_A / \rho^2 + p_B q_B / (1 - \rho)^2$ and $V''(\rho) = 2 p_A q_A / \rho^3 + 2 p_B q_B / (1 - \rho)^3 > 0$; setting $V'(\rho) = 0$ solves uniquely to $\rho_N$. For $F(\rho)$, expanding gives

$$F(\rho) = p_A q_A^2 + p_B q_B^2 + q_A q_B\Bigl(p_A\,\frac{1 - \rho}{\rho} + p_B\,\frac{\rho}{1 - \rho}\Bigr),$$

and differentiating directly yields

$$F'(\rho) = -\frac{q_A q_B\,\bigl(p_A(1 - \rho)^2 - p_B \rho^2\bigr)}{\rho^2(1 - \rho)^2}.$$

Since $q_A q_B > 0$ and $\rho \in (0, 1)$, $F'(\rho) < 0$ for $\rho < \rho_R$, $F'(\rho_R) = 0$, and $F'(\rho) > 0$ for $\rho > \rho_R$, proving $\rho_R = \sqrt{p_A}/(\sqrt{p_A} + \sqrt{p_B})$ is the unique global minimizer on $(0, 1)$.

## Remarks

When $1/2 < p_B < p_A < 1$, the variance $p_A q_A$ is strictly smaller than $p_B q_B$, so Neyman allocation satisfies $\rho_N < 1/2$ and assigns fewer subjects to the superior arm, motivating Rosenberger's failure-minimizing criterion $\rho_R$.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks, "Optimal adaptive designs for binary response trials", *Biometrics* 57(3) (2001), 909–913, Section 2 (derivation of $\rho_R = \sqrt{p_A}/(\sqrt{p_A} + \sqrt{p_B})$ and contrast with Neyman allocation), <https://doi.org/10.1111/j.0006-341X.2001.00909.x>.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 2, <https://doi.org/10.1002/047005588X>.
