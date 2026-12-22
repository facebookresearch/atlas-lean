# Positive frequencies for two Robin endpoints

Let $L>0$ and $\alpha,\beta\ge0$ with $\alpha+\beta>0$. For the real eigenproblem $-X''=\lambda X$ on $(0,L)$, impose $X'(0)=\alpha X(0)$ and $X'(L)=-\beta X(L)$. All eigenvalues are positive. They are $\lambda_n=\omega_n^2$, where the positive roots $\omega_n$ in increasing order satisfy

$$(\omega_n^2-\alpha\beta)\sin(\omega_n L)-(\alpha+\beta)\omega_n\cos(\omega_n L)=0.$$

An eigenfunction for each root is $X_n(x)=\omega_n\cos(\omega_n x)+\alpha\sin(\omega_n x)$. For each fixed $n\ge1$ the endpoint limits of the frequency are

$$\begin{array}{c|c}
(\alpha,\beta)\ \text{tend to} & \lim\omega_n\\ \hline
(0,0)\ \text{from above} &(n-1)\pi/L\\
(+\infty,+\infty)&n\pi/L\\
(0,+\infty)&(n-\tfrac12)\pi/L.
\end{array}$$

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the spatial eigenfunction is nonzero and twice continuously differentiable on the interval with endpoint traces of its derivatives; both derivatives in the conditions use the increasing coordinate.

## Proof depends on

- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): integration by parts gives $\lambda\int X^2=\int (X^{\prime})^2+\alpha X(0)^2+\beta X(L)^2$. Vanishing of the right side would make $X$ constant and then zero.
- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the left condition determines the sine and cosine coefficients up to scale; imposing the right condition gives the undivided root equation. Equivalently $\omega L-\arctan(\alpha/\omega)-\arctan(\beta/\omega)=(n-1)\pi$. The left side is strictly increasing for $\omega>0$; hence ordered roots can be followed without crossing poles of the tangent. For fixed $n$ and fixed $\omega>0$, the arctangent sum $\arctan(\alpha/\omega)+\arctan(\beta/\omega)$ tends to $0$, $\pi$ or $\pi/2$ in the three regimes; evaluating the left side at fixed frequencies slightly below and above $(n-1)\pi/L$, $n\pi/L$ or $(n-\tfrac12)\pi/L$ and using its monotonicity brackets $\omega_n$, which gives the three limits.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=145), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.6, (4.2.27)–(4.2.31), p. 135 and the undivided right-end calculation and limits (a)–(c), p. 136. The undivided equation retains all roots, including cases in which (4.2.30) is not a defined quotient.
- Pinned mathlib4: [`Real.tan_arctan`, `Real.arctan_strictMono`, `Real.tendsto_arctan_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L126-L193), for the inverse tangent and its phase limits; these do not state the Robin spectrum.
