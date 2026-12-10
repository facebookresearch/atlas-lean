# Adjoint-equation characterization of the infinitesimal phase response curve

The infinitesimal phase response curve along a hyperbolically stable neural limit cycle is the unique $T$-periodic solution of Malkin's adjoint linearized ODE normalized to have unit inner product with the limit-cycle velocity.

**Theorem.** Let $\Gamma = \{x_0(\phi)\}_{\phi \in [0, T)}$ be a hyperbolically stable $T$-periodic limit cycle ($T > 0$) of the $C^2$ neural oscillator $\dot{x} = F(x)$ with asymptotic phase map $\Theta$. Define the *infinitesimal phase response curve (iPRC)* $Z(\phi) = \nabla\Theta(x_0(\phi)) \in \mathbb{R}^n$ and let $J(\phi) = DF(x_0(\phi))$ be the Jacobian along $\Gamma$. Then $Z$ is the unique $T$-periodic continuously differentiable solution of the *adjoint equation*

$$
\frac{dZ}{d\phi}(\phi) = -J(\phi)^\top Z(\phi)
$$

subject to the pointwise normalization condition

$$
Z(\phi) \cdot F\bigl(x_0(\phi)\bigr) = 1 \qquad \text{for all } \phi \in [0, T).
$$

**Derivation.** For any perturbation $\delta x(t)$ solving the variational equation $\dot{\delta x} = J(t)\delta x$ along $x_0(t)$, expanding $\Theta(x_0(t) + \varepsilon\delta x(t))$ to first order in $\varepsilon$ shows that the linear phase shift $Z(t) \cdot \delta x(t)$ is constant in $t$. Differentiating gives $0 = (\dot{Z} + J^\top Z) \cdot \delta x$ for every variational solution $\delta x$, forcing $\dot{Z} = -J^\top Z$. Evaluating $\nabla\Theta(x)\cdot F(x) = 1$ on $x_0(\phi)$ gives $Z(\phi)\cdot F(x_0(\phi)) = 1$. Because $\Gamma$ is hyperbolically stable, Floquet multiplier $1$ is simple, making the normalized $T$-periodic adjoint solution unique.

## Depends on

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](asymptotic-phase-and-winfree-isochrons.md)

## Proof depends on

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](asymptotic-phase-and-winfree-isochrons.md)

## Sources

- G. B. Ermentrout and N. Kopell, "Multiple pulse interactions and averaging in systems of coupled neural oscillators," *Journal of Mathematical Biology* 29(3) (1991), 195–217. <https://doi.org/10.1007/BF00160535>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>
- H. Nakao, "Phase reduction approach to synchronisation of nonlinear oscillators," *Contemporary Physics* 57(2) (2016), 188–214. <https://doi.org/10.1080/00107514.2015.1094987>
