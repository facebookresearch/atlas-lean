# Preconditioned contraction theorem with an a posteriori error bound

A preconditioner $B$ that nearly inverts $DF(\bar u)$, together with bounds on the size and the Lipschitz constant of the preconditioned nonlinear part on a ball, yields a unique zero of $BF$ in that ball and an explicit bound on its distance to the approximation $\bar u$.

**Theorem (Figueras–Gameiro–de la Llave–Lessard, Theorem 2.2).** Let $X$ and $Y$ be Banach spaces, let $\bar u \in X$ and $\rho > 0$, write $B_\rho(\bar u) := \{u \in X : \|u - \bar u\| \le \rho\}$, and let $F$ map $B_\rho(\bar u)$ into $Y$ and be differentiable at $\bar u$ with derivative $DF(\bar u)$. Let $N_{\bar u}(z) := F(\bar u + z) - F(\bar u) - DF(\bar u) z$ for $\|z\| \le \rho$ be the nonlinear part of $F$ at $\bar u$, and let $B : Y \to X$ be a linear operator such that $B\,DF(\bar u) : X \to X$ is bounded and $BF$ and $B N_{\bar u}$ are continuous. Suppose that for some constants $b, K > 0$:

1. $\|I - B\,DF(\bar u)\| = \alpha < 1$;
2. $\|B(F(\bar u) + N_{\bar u}(z))\| \le b$ whenever $\|z\| \le \rho$;
3. the Lipschitz constant of $z \mapsto B N_{\bar u}(z)$ on $\{\|z\| \le \rho\}$ is less than $K$;
4. $b / (1 - \alpha) < \rho$;
5. $K / (1 - \alpha) < 1$.

Then there is exactly one $u^\ast \in B_\rho(\bar u)$ with $B F(u^\ast) = 0$, that is, exactly one fixed point of $u \mapsto u + B F(u)$ in $B_\rho(\bar u)$, and

$$
\|u^\ast - \bar u\| \le \frac{\|B F(\bar u)\|}{1 - \alpha - K}.
$$

If $B$ is injective, $u^\ast$ is the unique zero of $F$ in $B_\rho(\bar u)$.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Remarks

The source's claims beyond the statement above. The proof shows that $u \mapsto \bar u - (B\,DF(\bar u))^{-1} B (F(\bar u) + N_{\bar u}(u - \bar u))$ maps $B_\rho(\bar u)$ into itself with Lipschitz constant at most $K/(1 - \alpha)$; condition 1 makes $B\,DF(\bar u)$ invertible by a Neumann series. Theorem 2.3 is a radii-polynomial version of the same principle for the Newton-like map $u \mapsto u + MF(u)$ on a ball; the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md) is an analogue of it in weighted $\ell^1$ product spaces, not the same statement. Section 3 recasts steady states, traveling waves that are periodic in space, time-periodic solutions, and the invariant manifolds attached to steady states or periodic solutions, for semilinear evolution equations $u_t = Lu + N(u)$ such as the Kuramoto–Sivashinsky equation (Section 1, Eq. (2)), as zeros of such operators, with preconditioners such as $-L^{-1}$; Section 4 works with expansions in eigenfunctions of $L$ (Fourier or Taylor series) and weighted $\ell^1$ norms of their coefficients.

## Sources

- J.-L. Figueras, M. Gameiro, R. de la Llave, and J.-P. Lessard, *A framework for the numerical computation and a posteriori verification of invariant objects of evolution equations*, SIAM J. Appl. Dyn. Syst. 16(2) (2017), 1070–1088; locators as in the author copy [arXiv:1605.01086v1](https://arxiv.org/abs/1605.01086v1), dated May 3, 2016: Section 2.1, Eqs. (3)–(5), Remark 2.1 and Theorem 2.2; Section 2.1.1, Theorem 2.3; Sections 3.1–3.4 and 4.1–4.2, [DOI:10.1137/16M1073777](https://doi.org/10.1137/16M1073777).
